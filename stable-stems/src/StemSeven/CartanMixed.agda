{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.CartanMixed where

-- Restrict the two inputs to spaces where their cubes come from
-- spheres. The composite on their product is eight times the
-- reduction of the product of the cubes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.HITs.Sn using (S₊)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (_+ₖ_)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (leftDistr-⌣ₖ)
open import StemSeven.CartanTerms using (terms; pair; commute66)
open import StemSeven.CupBinomial using (cube)
open import StemSeven.LineCartan using (twocube)
open import StemSeven.CubeGenerator using (X; dimension)

K = coHomK 2
e : S₊ 6 → coHomK 6
e t = Tr.∣ t ∣ₕ
Lifted : K → Type₀
Lifted x = fiber e (cube x)

abstract
  lifts : (a : X → K) → PT.∥ ((x : X) → Lifted (a x)) ∥₁
  lifts a = dimension (λ x → Lifted (a x)) (λ x → isConnectedSubtr 7 1 (conn (cube (a x))))
    where
    conn : isConnectedFun 8 e
    conn = elim.isConnectedPrecompose e 8
      (λ F → (λ t → Tr.elim (λ z → F z .snd) t) , λ t → refl)

module Work (T : Pointed₀) (red : coHomK 12 → typ (Ω T))
  (add : (v w : coHomK 12) → red (v +ₖ w) ≡ red v ∙ red w)
  (ep : (p : typ (Ω T)) → p ∙ (p ∙ p) ≡ refl)
  (op : coHomK 8 → typ (Ω T))
  (plus : (v w : coHomK 8) → op (v +ₖ w) ≡ op v ∙ op w)
  (test : (a : S₊ 6) (v : K) → op (e a ⌣ₖ v) ≡ red (e a ⌣ₖ twocube v)) where
  L = typ (Ω T)
  d : L → L
  d p = p ∙ p
  v : K → K → L
  v x y = red (cube x ⌣ₖ cube y)
  private
    abstract
      half : (p : L) → d p ≡ refl → p ≡ refl
      half p eq = rUnit p ∙ cong (p ∙_) (sym eq) ∙ ep p

      cross : (x y : K) → Lifted y → op (cube y ⌣ₖ x) ≡ d (v y x)
      cross x y (a , q) = cong (λ z → op (z ⌣ₖ x)) (sym q) ∙ test a x
        ∙ cong red (cong (_⌣ₖ twocube x) q
          ∙ leftDistr-⌣ₖ 6 6 (cube y) (cube x) (cube x))
        ∙ add (cube y ⌣ₖ cube x) (cube y ⌣ₖ cube x)

      branch : (x y : K) → Lifted y → op (x ⌣ₖ twocube y) ≡ d (d (v y x))
      branch x y q = cong op (pair x y) ∙ plus (cube y ⌣ₖ x) (cube y ⌣ₖ x)
        ∙ cong d (cross x y q)

  abstract
    eight : (x y : K) → Lifted x → Lifted y → op (terms x y) ≡ d (d (d (v x y)))
    eight x y p q = plus (x ⌣ₖ twocube y) (y ⌣ₖ twocube x)
      ∙ cong₂ _∙_ (branch x y q ∙ cong d (cong d (cong red (commute66 (cube y) (cube x)))))
        (branch y x p)

    reflect : (a : X → K) → ((x y : X) → op (terms (a x) (a y)) ≡ refl) →
      PT.∥ ((x y : X) → v (a x) (a y) ≡ refl) ∥₁
    reflect a h = PT.map (λ p x y → half (v (a x) (a y)) (half (d (v (a x) (a y)))
      (half (d (d (v (a x) (a y)))) (sym (eight (a x) (a y) (p x) (p y)) ∙ h x y)))) (lifts a)
