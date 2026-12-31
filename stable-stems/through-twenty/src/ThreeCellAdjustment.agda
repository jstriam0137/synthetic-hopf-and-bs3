{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThreeCellAdjustment where

-- Subtract one auxiliary map when observation six is the nonzero
-- degree-61 class. The projections agree already on the whole complex.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.GroupoidLaws using (rUnit; rCancel)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Susp using (merid; toSusp)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (+ₖ≡id-ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Algebra.AbGroup.Base using (AbGroupStr)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHomRed; coHomFun∙; 0ₕ∙; _+ₕ∙_)
open import ThreeCellNormalized using (D)
open import ThreeCellLines using (first; first-cases)
import ThreeCellDifference
open ST using (∣_∣₂)

private
  module A = AbGroupStr (snd (coHomRedGr 60 ℤ/2 D))
  module B = AbGroupStr (snd (coHomRedGr 63 ℤ/2 D))
  abstract
    cancel : (u : coHomRed 61 ℤ/2 D) → u +ₕ∙ u ≡ 0ₕ∙ 61
    cancel = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 61)
        (funExt λ a → +ₖ≡id-ℤ/2 61 (fst u a)))

module On {X Y : Pointed₀} (p : Y →∙ X) (c : isConnected 40 (typ X)) (d : isConnected 40 (typ Y))
    (b₅ : coHomRed 60 ℤ/2 Y) (b₆ : coHomRed 61 ℤ/2 Y) (b₇ : coHomRed 63 ℤ/2 Y) where
  Switch = Σ[ w ∈ (D →∙ Y) ] (p ∘∙ w ≡ const∙ _ _) × (coHomFun∙ 60 w b₅ ≡ 0ₕ∙ 60)
    × (coHomFun∙ 61 w b₆ ≡ first) × (coHomFun∙ 63 w b₇ ≡ 0ₕ∙ 63)

  module At (b : D →∙ Y) where
    Result = Σ[ h ∈ (D →∙ Y) ] (∣ p ∘∙ h ∣₂ ≡ ∣ p ∘∙ b ∣₂)
      × (coHomFun∙ 60 h b₅ ≡ coHomFun∙ 60 b b₅)
      × (coHomFun∙ 61 h b₆ ≡ 0ₕ∙ 61)
      × (coHomFun∙ 63 h b₇ ≡ coHomFun∙ 63 b b₇)

    private
      module Change (u : coHomFun∙ 61 b b₆ ≡ first) (z : Switch) where
        w = fst z
        projection = fst (snd z)
        f = fst (snd (snd z))
        g = fst (snd (snd (snd z)))
        k = snd (snd (snd (snd z)))
        module M = ThreeCellDifference.At Y d b w using (module Effect; Difference; exists)

        module Along (h : D →∙ Y) (r : M.Difference h) where
          module E = M.Effect h r using (compare; pull)
          abstract
            image : ∣ p ∘∙ h ∣₂ ≡ ∣ p ∘∙ b ∣₂
            image = E.compare c p (p ∘∙ b) (λ a → rUnit _
              ∙ cong (toSusp X (fst p (fst b a)) ∙_) (sym (cong sym
                (cong (toSusp X) (cong (λ j → fst j a) projection) ∙ rCancel (merid (pt X))))))

            five : coHomFun∙ 60 h b₅ ≡ coHomFun∙ 60 b b₅
            five = E.pull 60 b₅ ∙ cong (coHomFun∙ 60 b b₅ +ₕ∙_) f ∙ A.+IdR _

            six : coHomFun∙ 61 h b₆ ≡ 0ₕ∙ 61
            six = E.pull 61 b₆ ∙ cong₂ _+ₕ∙_ u g ∙ cancel first

            seven : coHomFun∙ 63 h b₇ ≡ coHomFun∙ 63 b b₇
            seven = E.pull 63 b₇ ∙ cong (coHomFun∙ 63 b b₇ +ₕ∙_) k ∙ B.+IdR _

          result : Result
          result = h , image , five , six , seven

        obtain : T.∥ Result ∥₁
        obtain = T.map (λ { (h , r) → Along.result h r }) M.exists

    abstract
      adjust : T.∥ Switch ∥₁ → T.∥ Result ∥₁
      adjust sw = T.rec T.squash₁ (λ
        { (inl e) → T.∣ b , refl , refl , e , refl ∣₁
        ; (inr e) → T.rec T.squash₁ (Change.obtain e) sw })
          (first-cases (coHomFun∙ 61 b b₆))
