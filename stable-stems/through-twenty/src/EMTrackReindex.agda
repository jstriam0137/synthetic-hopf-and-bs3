{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EMTrackReindex where

-- Pull the endpoints to a test domain, or add tests on the same pair.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import Cubical.HITs.SetTruncation using (squash₂)
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import PointwiseAdem using (E)
open import EMTrackTest using (module At; module F)
open import AdamsTerms using (H)
import R43FoldClasses as Classes
import BinaryTrackMark as Bits
open IsGroupHom
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
open import Cubical.Data.Nat using (+-comm)
open import SyntheticGeometry.Cellular.HomotopyDimension using (inhabited)
import EMTrackMark as Marks

open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (rUnitₖ)

module On (k : ℕ) (X : Pointed₀) where
  module A = Marks.Over k X
  open A using (U; origin; plus; module AtTest)
  module D = A.D
  open D.On X using (Track; difference)
  n = suc k
  Test = AbGroupHom (H X n) Scalars
  Mark : Test → U → U → Type
  Mark ψ = AtTest.Mark ψ
  module Read (ψ : Test) = A.A.On X ψ
  abstract
    combine : (ψ α β : Test) →
        ((v : fst (H X n)) → fst ψ v ≡ fst α v F.+ fst β v) →
        {a b : U} → Mark α a b → Mark β a b → Mark ψ a b
    combine ψ α β e u v =
      (λ p → fst u p F.+ fst v p) , fst (snd u) , λ p q →
      cong₂ F._+_ (snd (snd u) p q) (snd (snd v) p q) ∙ Bits.exchange _ _ _ _
        ∙ cong (F._+ (fst u q F.+ fst v q)) (sym (e (difference p q)))

    same : (ψ α : Test) → ((v : fst (H X n)) → fst ψ v ≡ fst α v) →
      {a b : U} → Mark α a b → Mark ψ a b
    same ψ α e m = fst m , fst (snd m) , λ p q → snd (snd m) p q
      ∙ cong (F._+ fst m q) (sym (e (difference p q)))

    compare : (a b : U) → At.D.class (suc k) X a ≡ At.D.class (suc k) X b → T.∥ Track a b ∥₁
    compare a b h = T.map funExt⁻ (Classes.On.In.compare X (suc k) a b h)

  module AtMark (ψ : Test) where
    module M = AtTest ψ
    abstract
      add-null : {a b : U} → M.Null a → M.Null b → M.Null (plus a b)
      add-null m n = M.connect (M.sum m n) (M.fixed λ _ → rUnitₖ (suc (suc k)) _)

      constant : (v : E (suc n)) → M.Null (λ _ → v)
      constant v = M.Pair.Along.mark (λ _ → v) origin path (λ p x → p) (λ _ → false)
        λ p q → sym (cong (F._+ false) (cong (fst ψ) (kills p q) ∙ pres1 (snd ψ)) ∙ F.+IdR false)
        where
        path : T.∥ v ≡ 0ₖ (suc n) ∥₁
        path = inhabited (isConnectedPath 1 (isConnectedSubtr 2 (suc k)
          (subst (λ j → isConnected j (E (suc n))) (+-comm 2 (suc k))
            (isConnectedEM {G' = ℤ/2} (suc n)))) v _)
        kills : (p q : v ≡ 0ₖ (suc n)) → D.class X (λ _ → D.δ p q) ≡ 0ₕ∙ n
        kills p q = T.rec (squash₂ (D.class X (λ _ → D.δ p q)) (0ₕ∙ n))
          (λ e → cong (λ z → D.class X (λ _ → z)) e ∙ D.pointed X (const∙ _ _))
          (inhabited (isConnectedPath 1 (isConnectedSubtr 2 k
            (subst (λ j → isConnected j (E n)) (+-comm 2 k)
              (isConnectedEM {G' = ℤ/2} n))) (D.δ p q) (0ₖ n)))

      restrict : {Y : Pointed₀} (f : Y →∙ X) (φ : AbGroupHom (H Y n) Scalars) →
        ((v : fst (H X n)) → fst ψ v ≡ fst φ (coHomFun∙ n f v)) →
        {a b : U} → T.∥ Track a b ∥₁ →
        Marks.Over.AtTest.Mark k Y φ (λ y → a (fst f y)) (λ y → b (fst f y)) → M.Mark a b
      restrict f φ e h m = (λ p → fst m (λ y → p (fst f y))) , h , λ p q →
        snd (snd m) (λ y → p (fst f y)) (λ y → q (fst f y))
          ∙ cong (F._+ fst m (λ y → q (fst f y)))
            (cong (fst φ) (D.natural f (λ x → D.δ (p x) (q x))) ∙ sym (e (difference p q)))
