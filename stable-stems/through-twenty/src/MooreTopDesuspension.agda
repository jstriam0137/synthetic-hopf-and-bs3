{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreTopDesuspension where

-- Desuspend the pinch to the top sphere of a degree-p Moore space.
-- The resulting class has period p and is killed by the attaching
-- map itself. Only the two indicated stable-range steps are used.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInIm; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
open import ThreeByThree using (send; Period)
open import SuspendedClasses using (pointed)
open import HigherStems.TodaNullVariation using (module SameLeftClass)
import HigherStems.Toda as Toda
import HigherStems.TodaNaturality as Natural
open IsGroupHom
open S using (∣_∣₂)
open import Cubical.Foundations.Equiv using (isEquiv; secEq; invEq; _≃_)
open import Cubical.HITs.Susp using (north; merid; suspFun∙)
import Cubical.HITs.Pushout as P
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import HigherStems.SuspendedDegree using (ordinary-degree-class)
open import StemSeven.CellCollapse using (collapse)
open import HopfLiftDesuspension using (suspend-composite-at)

module At (n p : ℕ) where
  d = degree (suc n) p
  M = P.cofib∙ (fst d)
  q : M →∙ S₊∙ (suc (suc (suc n)))
  q = collapse , refl
  private
    e = suspFun∙ (fst d)
    null : (x : typ M) → fst e (fst q x) ≡ north
    null (P.inl _) = refl
    null (P.inr x) = sym (merid x)
    null (P.push x i) j = merid (fst d x) (i ∧ ~ j)

  module InDegree (k : ℕ) (s : isEquiv (fst (suspMapπ'Hom {A = S₊∙ (suc n)} k)))
    (r : isEquiv (fst (suspMapπ'Hom {A = S₊∙ (suc (suc n))} (suc k)))) where
    G = π'Gr (suc k) (S₊∙ (suc (suc n)))
    F = π'Gr (suc (suc k)) M
    H = π'Gr (suc (suc k)) (S₊∙ (suc (suc (suc n))))
    Q = π'∘∙Hom (suc (suc k)) q
    E = suspMapπ'Hom {A = S₊∙ (suc (suc n))} (suc k)
    W = S₊∙ (suc (suc k)) →∙ S₊∙ (suc (suc n))
    Descent : fst F → Type₀
    Descent y = Σ[ c ∈ W ] (∣ suspMap (suc k) c ∣₂ ≡ fst Q y) × Period p G ∣ c ∣₂ ×
      (d ∘∙ c ≡ const∙ _ _)
    private
      a = suspMapπ'Hom {A = S₊∙ (suc n)} k
      A : fst (π'Gr k (S₊∙ (suc n))) ≃ fst G
      A = fst a , s
      B : fst G ≃ fst H
      B = fst E , r
      post = π'∘∙Hom (suc k) d

      abstract
        scalar : (x : fst G) → fst post x ≡ pos p ℤ[ G ]· x
        scalar x = cong (fst post) (sym (secEq A x)) ∙ read (invEq A x)
          ∙ cong (pos p ℤ[ G ]·_) (secEq A x)
          where
          read : (u : fst (π'Gr k (S₊∙ (suc n)))) → fst post (fst a u) ≡ pos p ℤ[ G ]· fst a u
          read = S.elim (λ _ → S.isSetPathImplicit) λ u → target-degree u p

        zero : (y : fst F) → fst (π'∘∙Hom (suc (suc k)) e) (fst Q y) ≡ 1π' _
        zero = S.elim (λ _ → S.isSetPathImplicit) λ y → pointed
          (isConnectedSubtr 3 (suc n) (subst (λ j → isConnected j (typ (S₊∙ (suc (suc (suc n)))))) (Cubical.Data.Nat.+-comm 3 (suc n)) (sphereConnected (suc (suc (suc n))))))
          (e ∘∙ (q ∘∙ y)) (const∙ _ _) (funExt λ x → null (fst y x))

    abstract
      down : (y : fst F) → T.∥ Descent y ∥₁
      down y = pick (invEq B (fst Q y)) (secEq B (fst Q y))
        where
        pick : (z : fst G) → fst E z ≡ fst Q y → T.∥ Descent y ∥₁
        pick = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) λ c t →
          let u = cong ∣_∣₂ (suspend-composite-at (suc n) (suc k) d c)
                ∙ cong (fst (π'∘∙Hom (suc (suc k)) (suspMap (suc n) d))) t
              v = cong (λ h → fst (π'∘∙Hom (suc (suc k)) h) (fst Q y))
                (sym (SuspendedClasses.normalize (suc n) d))
              m = sym (Cubical.Foundations.Equiv.retEq B ∣ d ∘∙ c ∣₂)
                ∙ cong (invEq B) (u ∙ v ∙ zero y ∙ sym (pres1 (snd E)))
                ∙ Cubical.Foundations.Equiv.retEq B (1π' _)
          in T.map (λ l → c , t , sym (scalar ∣ c ∣₂) ∙ m , l) (Iso.fun S.PathIdTrunc₀Iso m)

      torsion : (y : fst F) → Period p H (fst Q y)
      torsion y = T.rec (S.squash₂ _ _) (λ { (c , t , k , _) →
        cong (pos p ℤ[ H ]·_) (sym t) ∙ send {n = p} E ∣ c ∣₂ k }) (down y)
