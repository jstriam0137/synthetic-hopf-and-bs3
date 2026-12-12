{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=120 #-}
module CrossQuad where

-- Precomposition by the join of two pinch doublings contributes
-- a factor of four. The proof uses the spanning-tree cycles of the
-- join and does not choose a sign for its sphere coordinate.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; cong-∙; cong₂Funct)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (∙Π; 1Π; ∙Π∘∙)
import Cubical.HITs.Join as Jn
import HalfSmashAxisHomotopy as Half
import MixedJoin
open import CrossLow using (Q∙; Q; o; δ∙; δ)
open import CrossBase using (Seven; twice)

open MixedJoin.Loops Q o using (cycle; first; second; origin; module For)

private
  variable X : Type₀
  variable e : X

dbl : (e ≡ e) → e ≡ e
dbl q = q ∙ q
quad : (e ≡ e) → e ≡ e
quad q = dbl (dbl q)

private
  pinch : (h : Q → e ≡ e) → h o ≡ refl → (a : Q) → h (δ a) ≡ dbl (h a)
  pinch {X} {e} h v a = cong (λ z → fst z a)
    (∙Π∘∙ 2 (idfun∙ Q∙) (idfun∙ Q∙) f ∙ cong₂ ∙Π (∘∙-idˡ f) (∘∙-idˡ f) ∙ sym double)
    where
    L = Ω (X , e)
    f : Q∙ →∙ L
    f = h , v
    module A = Half.Axes L L 2
    mul : (L ×∙ L) →∙ L
    mul = (λ z → fst z ∙ snd z) , sym (rUnit refl)
    double : mul ∘∙ A.pair f f ≡ ∙Π f f
    double = cong (mul ∘∙_) (sym (A.pair-splits f f))
      ∙ ∙Π∘∙ 2 (A.pair f 1Π) (A.pair 1Π f) mul
      ∙ cong₂ ∙Π (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x → sym (rUnit (h x))))
        (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x → sym (lUnit (h x))))

  cycleAt : (u a b : Q) → Jn.inl {B = Q} u ≡ Jn.inl u
  cycleAt u a b = MixedJoin.Loops.cycle Q u a b

  natural : (a b : Q) → cong twice (cycle a b) ≡ cycleAt (δ o) (δ a) (δ b)
  natural a b = cong-∙ twice ((Jn.push o o ∙ sym (Jn.push a o)) ∙ Jn.push a b)
      (sym (Jn.push o b))
    ∙ cong (_∙ sym (Jn.push (δ o) (δ b)))
      (cong-∙ twice (Jn.push o o ∙ sym (Jn.push a o)) (Jn.push a b)
       ∙ cong (_∙ Jn.push (δ a) (δ b)) (cong-∙ twice (Jn.push o o) (sym (Jn.push a o))))

  at-four : (f : Seven → X) {b : X} → ((z : Seven) → f (twice z) ≡ b) →
    (a c : Q) → quad (cong f (cycle a c)) ≡ refl
  at-four f h a c = cong dbl (sym (pinch (λ u → cong f (cycle a u))
      (cong (cong f) (second a)) c))
    ∙ sym (pinch (λ u → cong f (cycle u (δ c))) (cong (cong f) (first (δ c))) a)
    ∙ aux o (snd δ∙)
    where
    aux : (v : Q) → δ o ≡ v → cong f (cycleAt v (δ a) (δ c)) ≡ refl
    aux v = J (λ v _ → cong f (cycleAt v (δ a) (δ c)) ≡ refl)
      (cong (cong f) (sym (natural a c))
        ∙ subst (λ u → cong u (cycle a c) ≡ refl) (sym (funExt h)) refl)

  -- The diagonal comparison works at a varying base loop.
  unit : (v : e ≡ e) → refl ≡ v →
    Σ[ u ∈ (v ≡ dbl v) ] ((q : v ≡ v) → PathP (λ i → u i ≡ u i) (dbl q) (cong dbl q))
  unit {e = e} v = J {x = refl {x = e}} (λ v _ →
    Σ[ u ∈ (v ≡ dbl v) ] ((q : v ≡ v) → PathP (λ i → u i ≡ u i) (dbl q) (cong dbl q)))
    (rUnit refl , λ q → _▷_ {A = λ i → rUnit (refl {x = e}) i ≡ rUnit refl i}
      (λ i → (λ j → rUnit (q j) i) ∙ (λ j → lUnit (q j) i))
      (sym (cong₂Funct _∙_ q q)))

  shrink : {A : Type₀} {v w : A} (u : v ≡ w) {s : v ≡ v} {t : w ≡ w}
    → PathP (λ i → u i ≡ u i) s t → s ≡ refl → t ≡ refl
  shrink {v = v} u = J (λ w u → {s : v ≡ v} {t : w ≡ w}
    → PathP (λ i → u i ≡ u i) s t → s ≡ refl → t ≡ refl)
    (λ h r → sym h ∙ r) u

abstract
  carries : {v : e ≡ e} (h : v ≡ refl) (q : v ≡ v) → quad q ≡ refl → cong quad q ≡ refl
  carries {v = v} h q r = shrink (fst b) (snd b (cong dbl q))
    (shrink (fst a) (λ i → dbl (snd a q i)) r)
    where
    a : Σ[ u ∈ (v ≡ dbl v) ] ((q : v ≡ v) → PathP (λ i → u i ≡ u i) (dbl q) (cong dbl q))
    a = unit v (sym h)
    b : Σ[ u ∈ (dbl v ≡ quad v) ] ((q : dbl v ≡ dbl v) → PathP (λ i → u i ≡ u i) (dbl q) (cong dbl q))
    b = unit (dbl v) (sym h ∙ fst a)

  cancel : (f : Seven → e ≡ e) → ((z : Seven) → f (twice z) ≡ refl) →
    (z : Seven) → quad (f z) ≡ refl
  cancel f h z = sym (For.contract _ (λ x → quad (f x))
    (λ a c → carries at-origin (cong f (cycle a c)) (at-four f h a c)) z)
      ∙ cong quad at-origin ∙ cong dbl (sym (rUnit refl)) ∙ sym (rUnit refl)
    where
    at-origin : f origin ≡ refl
    at-origin = cong (λ y → f (Jn.inl y)) (sym (snd δ∙)) ∙ h origin
