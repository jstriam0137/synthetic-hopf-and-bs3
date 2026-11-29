{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Physical.MeridianConeRules where

-- Coherence for the actual cubical section filler.  The auxiliary based
-- path space is contractible; the ambient type is entirely unrestricted.
-- Projection preserves the complete squares, including their boundaries.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPath→Square; Square→compPath; compPathlEquiv; compPathrEquiv)
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Physical.ConeBoundaryRestriction as B
import SyntheticGeometry.BS3.Physical.GraphObservers as Obs

private
  variable ℓ : Level

unit-label : {Y : Type ℓ} {a b : Y} (p : a ≡ b)
  → p ∙ refl ≡ refl ∙ p
unit-label p = sym (rUnit p) ∙ lUnit p

norm : {Y : Type ℓ} {x y t : Y} {p : x ≡ y}
  {a : x ≡ t} {b : y ≡ t} → Square a b p refl → p ∙ b ≡ a
norm {a = a} sq = Square→compPath sq ∙ sym (rUnit a)

norm-canonical : {Y : Type ℓ} {x y t : Y} {p : x ≡ y}
  {a : x ≡ t} {b : y ≡ t} (w : p ∙ b ≡ a)
  → norm (compPath→Square (w ∙ rUnit a)) ≡ w
norm-canonical {p = p} {a = a} {b = b} w =
  cong (_∙ sym (rUnit a))
    (Obs.SquareConversion.square-retraction p refl a b (w ∙ rUnit a))
  ∙ sym (assoc w (rUnit a) (sym (rUnit a)))
  ∙ cong (w ∙_) (rCancel (rUnit a)) ∙ sym (rUnit w)

-- For fixed radii the retained section construction is an equivalence
-- from a complete edge equation to its complete square.
edge-equivalence : {Y : Type ℓ} {x y t : Y} (p : x ≡ y)
  (a : x ≡ t) (b : y ≡ t) (w : p ∙ b ≡ a)
  → (p ∙ refl ≡ refl ∙ p) ≃ Square (refl ∙ a) (refl ∙ b) p refl
edge-equivalence p a b w = compEquiv (congEquiv (compPathrEquiv b))
  (compEquiv (compPathrEquiv
    (sym (assoc refl p b) ∙ cong (refl ∙_) w ∙ rUnit (refl ∙ a)))
    (compEquiv (compPathlEquiv (assoc p refl b))
      (Obs.SquareConversion.square-equiv p refl (refl ∙ a) (refl ∙ b))))

edge-equivalence-beta : {Y : Type ℓ} {x y t : Y} (p : x ≡ y)
  (a : x ≡ t) (b : y ≡ t) (w : p ∙ b ≡ a) (e : p ∙ refl ≡ refl ∙ p)
  → edge-equivalence p a b w .fst e ≡ B.edge-path p refl refl p a b e w
edge-equivalence-beta p a b w e = refl

-- A contractible parameter space supplies one coherent calibration for
-- every radius in a family.  The resulting edge equation is chosen once
-- and does not depend on the moving center or radius parameters.
module Calibration {Y D : Type ℓ} {x y : Y}
  (contractible : isContr D) (initial : D) (p : x ≡ y)
  (target : D → Y) (a : (d : D) → x ≡ target d)
  (b : (d : D) → y ≡ target d)
  (square : (d : D) → Square (a d) (b d) p refl)
  (walk : (d : D) → p ∙ b d ≡ a d) where
  shifted : (d : D) → Square (refl ∙ a d) (refl ∙ b d) p refl
  shifted d i j = lUnit (square d i) i1 j
  edge : p ∙ refl ≡ refl ∙ p
  edge = invEq (edge-equivalence p (a initial) (b initial) (walk initial)) (shifted initial)
  initial-beta : B.edge-path p refl refl p (a initial) (b initial) edge (walk initial)
    ≡ shifted initial
  initial-beta = secEq (edge-equivalence p (a initial) (b initial) (walk initial)) (shifted initial)
  Coherence : D → Type ℓ
  Coherence d = PathP (λ k → Square (lUnit (a d) k) (lUnit (b d) k) p refl)
    (square d) (B.edge-path p refl refl p (a d) (b d) edge (walk d))
  initial-coherence : Coherence initial
  initial-coherence k i j = hcomp
    (λ h → λ
      { (k = i0) → square initial i j
      ; (k = i1) → initial-beta (~ h) i j
      ; (i = i0) → lUnit (a initial) k j
      ; (i = i1) → lUnit (b initial) k j
      ; (j = i0) → p i
      ; (j = i1) → target initial })
    (lUnit (square initial i) k j)
  coherence : (d : D) → Coherence d
  coherence d = subst Coherence (isContr→isProp contractible initial d) initial-coherence

module Calibrated {Y : Type ℓ} {x y : Y} (p : x ≡ y) where
  -- The final vertex and both radii move.  Fixing them would leave a
  -- potentially nontrivial two-dimensional loop space.
  Triangles : Type ℓ
  Triangles = Σ[ s ∈ singl y ] singlP (λ i → p (~ i) ≡ s .fst) (s .snd)
  triangles-contractible : isContr Triangles
  triangles-contractible = isContrΣ (isContrSingl y)
    (λ s → isContrSinglP (λ i → p (~ i) ≡ s .fst) (s .snd))
  apex : Triangles → Y
  apex z = z .fst .fst
  first : (z : Triangles) → x ≡ apex z
  first z = z .snd .fst
  last : (z : Triangles) → y ≡ apex z
  last z = z .fst .snd
  square : (z : Triangles) → Square (first z) (last z) p refl
  square z i j = z .snd .snd (~ i) j
  initial : Triangles
  initial = (y , refl) , p , (λ i j → p (~ i ∨ j))
  shifted : (z : Triangles) → Square (refl ∙ first z) (refl ∙ last z) p refl
  shifted z i j = lUnit (square z i) i1 j

  label : p ∙ refl ≡ refl ∙ p
  label = invEq (edge-equivalence p (first initial) (last initial) (norm (square initial)))
    (shifted initial)
  initial-beta : B.edge-path p refl refl p (first initial) (last initial)
    label (norm (square initial)) ≡ shifted initial
  initial-beta = secEq
    (edge-equivalence p (first initial) (last initial) (norm (square initial))) (shifted initial)

  Coherence : Triangles → Type ℓ
  Coherence z = PathP (λ k → Square (lUnit (first z) k) (lUnit (last z) k) p refl)
    (square z)
    (B.edge-path p refl refl p (first z) (last z) label (norm (square z)))
  initial-coherence : Coherence initial
  initial-coherence k i j = hcomp
    (λ h → λ
      { (k = i0) → square initial i j
      ; (k = i1) → initial-beta (~ h) i j
      ; (i = i0) → lUnit (first initial) k j
      ; (i = i1) → lUnit (last initial) k j
      ; (j = i0) → p i
      ; (j = i1) → apex initial })
    (lUnit (square initial i) k j)
  coherence : (z : Triangles) → Coherence z
  coherence z = subst Coherence
    (isContr→isProp triangles-contractible initial z) initial-coherence

unit-square : {Y : Type ℓ} {x y t : Y} {p : x ≡ y}
  {a : x ≡ t} {b : y ≡ t} (sq : Square a b p refl)
  → PathP (λ k → Square (lUnit a k) (lUnit b k) p refl)
      sq (B.edge-path p refl refl p a b (Calibrated.label p) (norm sq))
unit-square {t = t} {p = p} {a = a} {b = b} sq =
  Calibrated.coherence p ((t , b) , a , (λ i j → sq (~ i) j))

canonical-unit-square : {Y : Type ℓ} {x y t : Y} {p : x ≡ y}
  {a : x ≡ t} {b : y ≡ t} (w : p ∙ b ≡ a)
  → PathP (λ k → Square (lUnit a k) (lUnit b k) p refl)
    (compPath→Square (w ∙ rUnit a))
    (B.edge-path p refl refl p a b (Calibrated.label p) w)
canonical-unit-square {p = p} {a = a} {b = b} w k i j = hcomp
  (λ h → λ
    { (k = i0) → compPath→Square (w ∙ rUnit a) i j
    ; (k = i1) → B.edge-path p refl refl p a b (Calibrated.label p)
        (norm-canonical w h) i j
    ; (i = i0) → lUnit a k j
    ; (i = i1) → lUnit b k j
    ; (j = i0) → p i
    ; (j = i1) → a i1 })
  (unit-square (compPath→Square (w ∙ rUnit a)) k i j)
