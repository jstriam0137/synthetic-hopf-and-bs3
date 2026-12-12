{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.JamesAdemPair where

-- Extension of any sufficiently connected relation satisfied by two
-- spherical classes from S⁴ × S⁴ to the entire second James stage.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Wedge.Base using (⋁↪; fold⋁)
open import Cubical.HITs.Truncation using (∣_∣ₕ)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.James.Base as Wd
import Cubical.HITs.James.Inductive.Base as Iw
open import Cubical.Homotopy.Connected
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
open import StemSeven.JamesDimension
import StemSeven.JamesReading as J
import StemSeven.JamesProduct as T
import StemSeven.JamesMixedCup as M
import StemSeven.JamesQuadratic as Q

Relation = coHomK 4 → coHomK 8 → Type₀
u : S₊ 4 → coHomK 4
u = ∣_∣ₕ
Spherical : Relation → Type₀
Spherical R = (x y : S₊ 4) → R (u x +ₖ u y) (u x ⌣ₖ u y)
Connected : Relation → Type₀
Connected R = (x : coHomK 4) (y : coHomK 8) → isConnected 6 (R x y)

private
  V = P.Pushout (⋁↪ {A = X} {B = X}) fold⋁
  two : typ X → typ X → Stage.𝕁 2
  two b c = b Iw.∷ (c Iw.∷ Iw.[])
  chart = Stage.𝕁₂≃P[X×X←X⋁X→X]
  read₂ : Stage.𝕁 2 → Wd.James X
  read₂ w = T.as-words (Iw.incl w)
  two-read : (x y : typ X) → read₂ (two x y) ≡ x Wd.∷ y Wd.∷ Wd.[]
  two-read x y = cong T.as-words (Iw.unit (two x y))
    ∙ T.three-letters-agree (ptSn 4 , x , y) ∙ sym (Wd.unit (x Wd.∷ y Wd.∷ Wd.[]))
  singleQ : (x : typ X) → T.quadratic (x Wd.∷ Wd.[]) ≡ 0ₖ 8
  singleQ x = rUnitₖ 8 _ ∙ ⌣ₖ-0ₖ 4 4 (u x)
  doubleQ : (x y : typ X) → T.quadratic (x Wd.∷ y Wd.∷ Wd.[]) ≡ u x ⌣ₖ u y
  doubleQ x y = cong₂ _+ₖ_ (cong (u x ⌣ₖ_) (rUnitₖ 4 _)) (singleQ y) ∙ rUnitₖ 8 _
  doubleL : (x y : typ X) → T.linear (x Wd.∷ y Wd.∷ Wd.[]) ≡ u x +ₖ u y
  doubleL x y = cong (u x +ₖ_) (rUnitₖ 4 _)

module Extend (R : Relation) (conn : Connected R) (pair : Spherical R) where
  private
    fibre : Stage.𝕁 2 → Type₀
    fibre w = R (T.linear (read₂ w)) (T.quadratic (read₂ w))
    H : V → Type₀
    H t = fibre (invEq chart t)
    low : (t : V) → isConnected 6 (H t)
    low t = conn _ _
    letters : (x y : typ X) → fibre (two x y)
    letters x y = transport (sym (cong₂ R
      (cong T.linear (two-read x y) ∙ doubleL x y)
      (cong T.quadratic (two-read x y) ∙ doubleQ x y))) (pair x y)
    left : (p : typ X × typ X) → H (P.inl p)
    left (x , y) = subst fibre (sym (retEq chart (two x y))) (letters x y)
    glue : ((x : typ X) → H (P.inr x)) → PT.∥ ((w : Stage.𝕁 2) → fibre w) ∥₁
    glue right = PT.map (λ h w → subst fibre (retEq chart w) (assemble h (fst chart w)))
      (dim-wedge seams (λ w → isConnectedPathP 5 (low (P.inr (fold⋁ w))) _ _))
      where
      seams : W → Type₀
      seams w = PathP (λ i → H (P.push w i)) (left (⋁↪ w)) (right (fold⋁ w))
      assemble : ((w : W) → seams w) → (t : V) → H t
      assemble h (P.inl p) = left p
      assemble h (P.inr x) = right x
      assemble h (P.push w i) = h w i
  section : PT.∥ ((c : typ J.stage) → R (M.linear c) (Q.quadratic₂ c)) ∥₁
  section = PT.map (λ f c → f (fst J.J₂.C≃J₂ c)) (PT.rec PT.squash₁ glue
    (dim-sphere (λ x → H (P.inr x)) (λ x → isConnectedSubtr 5 1 (low (P.inr x)))))
