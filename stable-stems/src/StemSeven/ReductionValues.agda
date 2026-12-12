{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ReductionValues where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure

private
  module ReductionCongruence where
    -- Passing from congruence of integral cohomology classes
    -- to homotopy after reduction of representatives.
    open import Cubical.Foundations.HLevels using (isPropΠ)
    open import Cubical.Foundations.GroupoidLaws using (rUnit)
    open import Cubical.Foundations.Isomorphism using (Iso)
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.PropositionalTruncation as T
    open import StemSeven.LoopCoefficient using (triple)

    module At (B : Type₀) (n : ℕ) (V : Pointed₀) (red : coHomK n → pt V ≡ pt V)
      (add : (x y : coHomK n) → red (x +ₖ y) ≡ red x ∙ red y)
      (kill : (x : coHomK n) → red (triple x) ≡ refl)
      (g h : B → coHomK n) where
      abstract
        step : (v : B → coHomK n) → ST.∣ g ∣₂ ≡ ST.∣ (λ x → h x +ₖ triple (v x)) ∣₂ →
          T.∥ ((x : B) → red (g x) ≡ red (h x)) ∥₁
        step v eq = T.map (λ (q : g ≡ (λ x → h x +ₖ triple (v x))) x → cong red (funExt⁻ q x)
          ∙ add (h x) (triple (v x)) ∙ cong (red (h x) ∙_) (kill (v x))
          ∙ sym (rUnit (red (h x)))) (Iso.fun ST.PathIdTrunc₀Iso eq)

        apply : (v : coHom n B) → ST.∣ g ∣₂ ≡ ST.∣ h ∣₂ +ₕ (v +ₕ (v +ₕ v)) →
          T.∥ ((x : B) → red (g x) ≡ red (h x)) ∥₁
        apply = ST.elim {B = λ v → ST.∣ g ∣₂ ≡ ST.∣ h ∣₂ +ₕ (v +ₕ (v +ₕ v)) →
          T.∥ ((x : B) → red (g x) ≡ red (h x)) ∥₁}
          (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) step

private
  module ReductionSign where
    open import Cubical.Foundations.GroupoidLaws using (rUnit)
    open import Cubical.Foundations.Path using (compPathl-cancel)

    module At (n : ℕ) (V : Pointed₀) (red : coHomK n → pt V ≡ pt V)
      (add : (x y : coHomK n) → red (x +ₖ y) ≡ red x ∙ red y)
      (zero : red (0ₖ n) ≡ refl) where
      abstract
        signed : (x : coHomK n) → red (-ₖ x) ≡ sym (red x)
        signed x = sym (compPathl-cancel (sym (red x)) (red (-ₖ x)))
          ∙ cong (sym (red x) ∙_) (sym (add x (-ₖ x)) ∙ cong red (rCancelₖ n x) ∙ zero)
          ∙ sym (rUnit (sym (red x)))

-- Three possible homotopy classes after additive reduction from
-- a cyclic integral cohomology group, including function space targets.
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import StemSeven.LoopCoefficient using (triple)
import StemSeven.ThreeResidues as R

module At (B : Type₀) (n : ℕ) (V : Pointed₀) (red : coHomK n → pt V ≡ pt V)
  (add : (x y : coHomK n) → red (x +ₖ y) ≡ red x ∙ red y)
  (kill : (x : coHomK n) → red (triple x) ≡ refl)
  (zero : red (0ₖ n) ≡ refl) (e : GroupEquiv (coHomGr n B) ℤGroup)
  (g v : B → coHomK n) where
  private
    module A = R.For (coHomGr n B) e
    module S = ReductionSign.At n V red add zero
    agree : (h : B → coHomK n) → A.Same ST.∣ g ∣₂ ST.∣ h ∣₂ →
      T.∥ ((x : B) → red (g x) ≡ red (h x)) ∥₁
    agree h (y , p) = ReductionCongruence.At.apply B n V red add kill g h y p

  Cases = ((x : B) → red (g x) ≡ refl) ⊎
    (((x : B) → red (g x) ≡ red (v x)) ⊎ ((x : B) → red (g x) ≡ sym (red (v x))))

  abstract
    classify : fst (fst e) ST.∣ v ∣₂ ≡ pos 1 → T.∥ Cases ∥₁
    classify unit = choose (A.residues ST.∣ v ∣₂ unit ST.∣ g ∣₂)
      where
      choose : A.Same ST.∣ g ∣₂ (0ₕ n) ⊎
         (A.Same ST.∣ g ∣₂ ST.∣ v ∣₂ ⊎ A.Same ST.∣ g ∣₂ (-ₕ ST.∣ v ∣₂)) → T.∥ Cases ∥₁
      choose (inl z) = T.map (λ h → inl λ x → h x ∙ zero) (agree (λ _ → 0ₖ n) z)
      choose (inr (inl y)) = T.map (λ h → inr (inl h)) (agree v y)
      choose (inr (inr y)) = T.map (λ h → inr (inr λ x → h x ∙ S.signed (v x)))
        (agree (λ x → -ₖ v x) y)
