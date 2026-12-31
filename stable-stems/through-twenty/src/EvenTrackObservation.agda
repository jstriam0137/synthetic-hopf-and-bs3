{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EvenTrackObservation where

-- Even suspensions preserve the difference of two null components.
-- No stable range condition is required.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (lCancel)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero; _+_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom; isInKer)
open import HigherStems.TodaNullVariation using (module Adjunct)
import DiagonalNull as D
open import SuspensionComposition using (S; module Along)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open ST using (∣_∣₂)
open IsGroupHom

double : ℕ → ℕ
double zero = zero
double (suc k) = suc (suc (double k))

module At {n m d : ℕ} (f : S m →∙ S d) (g : S n →∙ S m) where
  G : ℕ → Group₀
  G k = π'Gr (suc (k + n)) (S (k + d))
  E : (k : ℕ) → GroupHom (G k) (G (suc k))
  E k = suspMapπ'Hom {A = S (k + d)} (suc (k + n))
  raise : (k : ℕ) → GroupHom (G 0) (G k)
  raise 0 = idGroupHom
  raise (suc k) = compGroupHom (raise k) (E k)
  F : (k : ℕ) → S (k + m) →∙ S (k + d)
  F k = Along.ordinary m d k f
  R : (k : ℕ) → S (k + n) →∙ S (k + m)
  R k = Along.ordinary n m k g
  Null : ℕ → Type₀
  Null k = F k ∘∙ R k ≡ const∙ _ _
  Component : ℕ → Type₀
  Component k = ST.∥ Null k ∥₂
  suspend : (k : ℕ) → Null 0 → Null k
  suspend 0 p = p
  suspend (suc k) p = D.lift (F k) (R k) (suspend k p)
  δ : (k : ℕ) → Null k → Null k → fst (G k)
  δ k p q = ∣ Adjunct.map (S₊∙ (suc (k + n))) _ (sym p ∙ q) ∣₂

  module Pair (p q : Null 0) where
    x : (k : ℕ) → fst (G k)
    x k = δ k (suspend k p) (suspend k q)
    private
      abstract
        once : (k : ℕ) → x (suc k) ≡ GroupStr.inv (snd (G (suc k))) (fst (E k) (x k))
        once k = cong ∣_∣₂ (D.Pair.difference (F k) (R k) (suspend k p) (suspend k q))

        twice : (k : ℕ) → x (suc (suc k)) ≡ fst (E (suc k)) (fst (E k) (x k))
        twice k = once (suc k) ∙ cong (GroupStr.inv (snd (G (suc (suc k)))))
          (cong (fst (E (suc k))) (once k) ∙ presinv (snd (E (suc k))) (fst (E k) (x k)))
          ∙ GroupTheory.invInv (G (suc (suc k))) (fst (E (suc k)) (fst (E k) (x k)))

    abstract
      formula : (k : ℕ) → x (double k) ≡ fst (raise (double k)) (x 0)
      formula zero = refl
      formula (suc k) = twice (double k) ∙ cong (fst (E (suc (double k))))
        (cong (fst (E (double k))) (formula k))

      kernel : (k : ℕ) → ∣ suspend (double k) p ∣₂ ≡ ∣ suspend (double k) q ∣₂ →
        isInKer (raise (double k)) (x 0)
      kernel k h = sym (formula k) ∙ T.rec (ST.squash₂ _ _) (λ t →
        cong ∣_∣₂ (cong (Adjunct.map (S₊∙ (suc (double k + n))) _)
          (cong (sym (suspend (double k) p) ∙_) (sym t) ∙ lCancel _)
          ∙ Adjunct.unit (S₊∙ (suc (double k + n))) _)) (Iso.fun ST.PathIdTrunc₀Iso h)
