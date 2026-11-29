{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.OuterCone where

-- Native coherent contraction of a graph lying in an outer join cone.
-- Moving the cone centre is proved as a path of the complete cone data.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPath→Square; Square→compPath)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (Unit*; tt*; isPropUnit*)
import Cubical.HITs.Join as Jn
import SyntheticGeometry.Cellular.CapGluing as G

private
  variable ℓ : Level

module Coordinates {N Q : Type ℓ} where
  ray : N ⊎ Q → Jn.join N Q
  ray (inl n) = Jn.inl n
  ray (inr q) = Jn.inr q
  Wire : N ⊎ Q → N ⊎ Q → Type ℓ
  Wire (inl n) (inl m) = n ≡ m
  Wire (inr q) (inr r) = q ≡ r
  Wire (inl n) (inr q) = Unit*
  Wire (inr q) (inl n) = Unit*
  segment : (x y : N ⊎ Q) → Wire x y → ray x ≡ ray y
  segment (inl n) (inl m) e = cong Jn.inl e
  segment (inl n) (inr q) e = Jn.push n q
  segment (inr q) (inl n) e = sym (Jn.push n q)
  segment (inr q) (inr r) e = cong Jn.inr e
  Chart : Q → N ⊎ Q → Type ℓ
  Chart q (inl _) = Unit*
  Chart q (inr r) = r ≡ q
  Permits : (q : Q) (x y : N ⊎ Q) → Wire x y → Chart q x → Chart q y → Type ℓ
  Permits q (inl n) y e a b = Unit*
  Permits q (inr u) (inl n) e a b = Unit*
  Permits q (inr u) (inr v) e a b = e ∙ b ≡ a
  radius : (q : Q) (x : N ⊎ Q) → Chart q x → ray x ≡ Jn.inr q
  radius q (inl n) _ = Jn.push n q
  radius q (inr u) p = cong Jn.inr p

  walk : (q : Q) (x y : N ⊎ Q) (e : Wire x y) (a : Chart q x) (b : Chart q y)
    → Permits q x y e a b → segment x y e ∙ radius q y b ≡ radius q x a
  walk q (inl n) (inl m) e a b permitted =
    Square→compPath (λ i j → Jn.push (e i) q j) ∙ sym (rUnit (Jn.push n q))
  walk q (inl n) (inr u) e a b permitted =
    sym (Square→compPath (λ i j → Jn.push n (b i) j)) ∙ sym (lUnit (Jn.push n q))
  walk q (inr u) (inl n) e a b permitted =
    J (λ q p → sym (Jn.push n u) ∙ Jn.push n q ≡ cong Jn.inr p)
      (lCancel (Jn.push n u)) a
  walk q (inr u) (inr v) e a b permitted =
    sym (cong-∙ Jn.inr e b) ∙ cong (cong Jn.inr) permitted

  permits-prop : isGroupoid Q → (q : Q) (x y : N ⊎ Q) (e : Wire x y)
    (a : Chart q x) (b : Chart q y) → isProp (Permits q x y e a b)
  permits-prop one q (inl n) y e a b = isPropUnit*
  permits-prop one q (inr u) (inl n) e a b = isPropUnit*
  permits-prop one q (inr u) (inr v) e a b = one u q _ _

  Follows : {x y : Q} → x ≡ y → (v : N ⊎ Q) → Chart x v → Chart y v → Type ℓ
  Follows p (inl n) a b = Unit*
  Follows p (inr q) a b = a ∙ p ≡ b
  follows-path : {x y : Q} (p : x ≡ y) (v : N ⊎ Q) (a : Chart x v) (b : Chart y v)
    → Follows p v a b → PathP (λ i → Chart (p i) v) a b
  follows-path p (inl n) a b f = isPropUnit* a b
  follows-path p (inr q) a b f = compPath→Square (sym (lUnit b) ∙ sym f)

module Graph {N Q V E : Type ℓ} (l r : E → V) (tag : V → N ⊎ Q)
  (wire : (e : E) → Coordinates.Wire (tag (l e)) (tag (r e)))
  (f : G.Graph V E l r → Jn.join N Q)
  (node : (v : V) → f (G.vertex v) ≡ Coordinates.ray (tag v))
  (edge : (e : E) → cong f (G.edge e) ∙ node (r e)
    ≡ node (l e) ∙ Coordinates.segment (tag (l e)) (tag (r e)) (wire e)) where
  open Coordinates {N = N} {Q = Q}
  Weights : Q → Type ℓ
  Weights q = (v : V) → Chart q (tag v)
  Laws : (q : Q) → Weights q → Type ℓ
  Laws q w = (e : E) → Permits q (tag (l e)) (tag (r e)) (wire e) (w (l e)) (w (r e))
  Cones = Σ[ q ∈ Q ] Σ[ w ∈ Weights q ] Laws q w

  section : (c : Cones) (x : G.Graph V E l r) → f x ≡ Jn.inr (c .fst)
  section c (G.vertex v) = node v ∙ radius (c .fst) (tag v) (c .snd .fst v)
  section c (G.edge e i) j = compPath→Square
    (assoc (cong f (G.edge e)) (node (r e)) (radius (c .fst) (tag (r e)) (c .snd .fst (r e)))
      ∙ cong (_∙ radius (c .fst) (tag (r e)) (c .snd .fst (r e))) (edge e)
      ∙ sym (assoc (node (l e)) (segment (tag (l e)) (tag (r e)) (wire e))
        (radius (c .fst) (tag (r e)) (c .snd .fst (r e))))
      ∙ cong (node (l e) ∙_) (walk (c .fst) (tag (l e)) (tag (r e)) (wire e)
        (c .snd .fst (l e)) (c .snd .fst (r e)) (c .snd .snd e))
      ∙ rUnit (node (l e) ∙ radius (c .fst) (tag (l e)) (c .snd .fst (l e)))) i j

  cone-path : isGroupoid Q → (c d : Cones) (p : c .fst ≡ d .fst)
    → ((v : V) → Follows p (tag v) (c .snd .fst v) (d .snd .fst v))
    → c ≡ d
  cone-path one c d p follows i = p i , weights i , laws i
    where
    weights : PathP (λ i → Weights (p i)) (c .snd .fst) (d .snd .fst)
    weights i v = follows-path p (tag v) _ _ (follows v) i
    laws : PathP (λ i → Laws (p i) (weights i)) (c .snd .snd) (d .snd .snd)
    laws = isProp→PathP (λ i → isPropΠ (λ e → permits-prop one (p i)
      (tag (l e)) (tag (r e)) (wire e) (weights i (l e)) (weights i (r e)))) _ _

  change : isGroupoid Q → (c d : Cones) (p : c .fst ≡ d .fst)
    → ((v : V) → Follows p (tag v) (c .snd .fst v) (d .snd .fst v))
    → (z : G.Graph V E l r) → section c z ∙ cong Jn.inr p ≡ section d z
  change one c d p follows z =
    sym (Square→compPath (λ i j → section (cone-path one c d p follows i) z j))
      ∙ sym (lUnit (section d z))
