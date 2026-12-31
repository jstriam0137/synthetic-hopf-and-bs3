{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesRimTrack where

-- The fibre of the James bottom inclusion comes with a based
-- nullhomotopy after suspension, already on representatives.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rCancel)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid; toSuspPointed)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
import StemSeven.JamesStage as Stage

abstract
  lift-zero : {X : Pointed₀} (n : ℕ) {x : S₊∙ (suc n) →∙ X} →
    x ≡ const∙ _ _ → suspMap n x ≡ const∙ _ _
  lift-zero {X} n e = cong (suspMap n) e ∙ ΣPathP (funExt (λ
    { north → refl ; south → refl ; (merid a i) j → rCancel (merid (pt X)) j i }) , refl)

module At (n : ℕ) (r : S₊∙ (suc n) →∙ Stage.At.Q.fib 13) where
  private
    module M = Stage.At 13
    module Read = M.J₂.LoopComparison 15 (sphereConnected 15)
      (isConnectedSubtr 2 14 (sphereConnected 15))
    j = M.bottom
    p : M.Q.fib →∙ S₊∙ 15
    p = fst , refl

  v = p ∘∙ r

  abstract
    filled : j ∘∙ v ≡ const∙ _ _
    filled = constantPointed≡ (j ∘∙ v) (funExt λ x → snd (fst r x))

    first : suspMap n v ≡ const∙ _ _
    first = ΣPathP (funExt (λ
      { north → refl ; south → refl ; (merid a i) l → contracted a l i }) , refl)
      where
      contracted : (a : S₊ (suc n)) → fst (toSuspPointed (S₊∙ 15)) (fst v a) ≡ refl
      contracted a = sym (Read.bottom-is-suspension-unit (fst v a))
        ∙ cong Read.cell→Ω (snd (fst r a) ∙ sym (snd j))
        ∙ Read.bottom-is-suspension-unit _ ∙ snd (toSuspPointed (S₊∙ 15))
