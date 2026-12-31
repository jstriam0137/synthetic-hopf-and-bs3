{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TernaryCoefficientTower where

-- A choice of mod-three coefficient map can be lowered through any
-- finite number of loops, retaining the connectivity and null law.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.Pushout as P
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Connected
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (0ₖ; _+ₖ_)
open import Cubical.ZCohomology.Properties using (isConnectedKn; Kn→ΩKn+1; Kn≃ΩKn+1)
open import StemSeven.LoopCoefficient using (module Down; triple)
open import StemSeven.JamesModThree using (module At)
open import RaiseFirstPower using (Loops)

record Coeff (n : ℕ) (Y : Pointed₀) : Type₀ where
  field
    op : coHomK-ptd (suc n) →∙ Y
    three : (x : coHomK (suc n)) → fst op (triple x) ≡ pt Y
    reduction : isConnectedFun (2 + n) (fst op)
    level : isOfHLevel (3 + n) (typ Y)

module Top (n : ℕ) where
  module A = At (suc n)
  Y : Pointed₀
  Y = A.Z , A.ρ (0ₖ (2 + n))
  seam : (x : coHomK (2 + n)) → Tr.∣ P.inl tt ∣ₕ ≡ A.ρ (triple x)
  seam x i = Tr.∣ P.push x i ∣ₕ
  abstract
    connected : isConnectedFun (3 + n) A.ρ
    connected = isConnectedComp Tr.∣_∣ₕ P.inr (3 + n)
      (isConnectedFunSubtr (3 + n) 1 _ (elim.isConnectedPrecompose Tr.∣_∣ₕ (4 + n)
        (λ F → (λ s → Tr.elim (λ z → F z .snd) s) , λ s → refl)))
      (inrConnected (3 + n) (λ _ → tt) A.three
        (isConnected→isConnectedFun (3 + n) (isConnectedKn (suc n))))
  initial : Coeff (suc n) Y
  initial = record { op = A.ρ , refl ; three = λ x → sym (seam x) ∙ seam (0ₖ (2 + n))
                 ; reduction = connected ; level = A.truncated }

module Lower {n : ℕ} {Y : Pointed₀} (a : Coeff (suc n) Y) where
  module A = Coeff a
  module D = Down n Y A.op A.three
  abstract
    connected : isConnectedFun (2 + n) (fst D.op)
    connected = subst (isConnectedFun (2 + n)) (funExt λ x → sym (D.loop x))
      (isConnectedComp (fst (Ω→ A.op)) (Kn→ΩKn+1 (suc n)) (2 + n)
        (isConnectedΩ→ (2 + n) A.op A.reduction)
        (isEquiv→isConnected _ (snd (Kn≃ΩKn+1 {n = suc n})) (2 + n)))

  next : Coeff n (Ω Y)
  next = record { op = D.op ; three = D.three ; reduction = connected
                 ; level = isOfHLevelPath' (3 + n) A.level _ _ }

  abstract
    exponent : (p : typ (Ω Y)) → p ∙ (p ∙ p) ≡ refl
    exponent = Iso.inv (elim.isIsoPrecompose (fst D.op) (2 + n)
      (λ p → (p ∙ (p ∙ p) ≡ refl) , isOfHLevelPath' (2 + n) (Coeff.level next) _ _) connected)
      (λ x → sym (D.add x (x +ₖ x) ∙ cong (fst D.op x ∙_) (D.add x x)) ∙ D.three x)

opaque
  iterate : (n k : ℕ) {Y : Pointed₀} → Coeff (k + n) Y → Coeff n (Loops k Y)
  iterate n zero a = a
  iterate n (suc k) a = iterate n k (Lower.next a)
