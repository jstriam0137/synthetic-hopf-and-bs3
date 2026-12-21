{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimTower where

-- Propagate a live square through a composite of suspensions.
-- Only the composite needs to be injective.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid; Susp; Susp∙; suspFun; suspFun∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂; ∥_∥₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Relation.Nullary using (¬_)

open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.HITs.Susp using (toSusp)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import SuspendedClasses using (pointed)
open import RimWalk
open Walk
open import RimTransit using (Compare; module Shift)
open import SuspensionComposition using (S; raise; iterate; module Along)

abstract
  adj-agree : {Z : Pointed₀} (m : ℕ) (f : S m →∙ Z) →
    adj (toSusp Z ∘ fst f) ≡ fst (suspMap m f)
  adj-agree m f = funExt λ { north → refl ; south → refl ; (merid x i) → refl }

  represent : (m n k : ℕ) (f : S m →∙ S n) →
    fst (iterate m n k) ∣ f ∣₂ ≡ ∣ raise m n k f ∣₂
  represent m n zero f = refl
  represent m n (suc k) f = cong (fst (suspMapπ'Hom {A = S (k + n)} (k + m))) (represent m n k f)

module Climb (m c b z : ℕ) (f : S c →∙ S z) (d : S c →∙ S c) (h : S b →∙ S c)
  (r : S m →∙ S c) (s : S m →∙ S b) where
  Row : (k : ℕ) → (typ (S (k + c)) → typ (S (k + z))) → Type₀
  Row k a = Walk {z = pt (S (k + z))} a
    (fst (Along.ordinary c c k d)) (fst (Along.ordinary b c k h))
    (fst (Along.ordinary m c k r)) (fst (Along.ordinary m b k s))
  lifted : (k : ℕ) → typ (S (k + c)) → typ (S (k + z))
  lifted k = fst (raise c z k f)
  module Start (w : Row 0 (fst f)) where
    v : S (suc m) →∙ S z
    v = value w
    top : (k : ℕ) → S (suc (k + m)) →∙ S (k + z)
    top zero = v
    top (suc k) = suspMap (suc (k + m)) (top k)
    Tgt : (k : ℕ) → (typ (S (k + c)) → typ (S (k + z))) → Type₁
    Tgt k a = Σ[ t ∈ Row k a ] Compare k (value t) (top k)

    abstract
      advance : (k : ℕ) → Tgt k (lifted k) → Tgt (suc k) (lifted (suc k))
      advance k (old , proof) = subst (Tgt (suc k)) (adj-agree {Z = S (k + z)} (k + c) (raise c z k f))
        (U.upper , U.step k (top k) proof)
        where
        module U = Shift {m = k + m} {C = typ (S (k + c))} {B = typ (S (k + b))} {Z = S (k + z)}
          {f = lifted k} {d = fst (Along.ordinary c c k d)} {h = fst (Along.ordinary b c k h)}
          {r = fst (Along.ordinary m c k r)} {s = fst (Along.ordinary m b k s)} old

      repeat : (k : ℕ) → Tgt k (lifted k)
      repeat zero = w , λ W c g q → T.∣ q ∣₁
      repeat (suc k) = advance k (repeat k)

      climb : (k : ℕ) → isConnected (4 + k) (typ (S (k + z))) →
        isConnected 3 (typ (S (k + z))) →
        ¬ (∣ top k ∣₂ ≡ ∣ const∙ _ _ ∣₂) →
        Σ[ u ∈ Row k (lifted k) ] Live u
      climb k c c₀ nz = fst high , λ zero' →
        T.rec isProp⊥ (λ eq → T.rec isProp⊥ (λ q → nz (pointed c₀ _ _ q))
          (snd high _ c (λ x → x) (cong fst eq))) (Iso.fun ST.PathIdTrunc₀Iso zero')
        where
        high : Tgt k (lifted k)
        high = repeat k
