{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=120 #-}
module CrossLow where

-- The two input slots of an auxiliary path are killed independently.
-- The first uses π₄S³, the second π₃(Map₊(S³,ΩS³)) = π₇S³.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rCancel; rUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv using (_≃_; equivFun; invEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
open import Cubical.Algebra.Group.GroupPath using (GroupPath)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupEquiv)
open import StemSeven.JamesThirdStem using (EtaOnto)
open import StemSeven.CircleExponents using (Exponent; at-three; at-six)

Q∙ = S₊∙ 3
Q = S₊ 3
o = ptSn 3
δ∙ : Q∙ →∙ Q∙
δ∙ = ∙Π (idfun∙ Q∙) (idfun∙ Q∙)
δ = fst δ∙

private
  L = Ω Q∙
  U = typ L
  K = Q∙ →∙ L ∙

  abstract
    shift : (n : ℕ) (A : Pointed₀) → π'Gr n (Ω A) ≡ π'Gr (suc n) A
    shift n A = fst (GroupPath _ _) (GroupIso→GroupEquiv (π'Gr≅πGr n (Ω A)))
      ∙ fst (GroupPath _ _) (GroupIso→GroupEquiv (GrIso-πΩ-π {A = A} n))
      ∙ sym (fst (GroupPath _ _) (GroupIso→GroupEquiv (π'Gr≅πGr (suc n) A)))

    exponent : EtaOnto → Exponent 2 (π'Gr 2 K)
    exponent eta = subst (Exponent 2) (sym p) (at-six eta)
      where
      eq : (Ω^ 3) L ≡ K
      eq = ua∙ (Ω→SphereMap 3 , isEquiv-Ω→SphereMap 3) (Ω→SphereMapId2 3)
      p : π'Gr 2 K ≡ π'Gr 5 L
      p = cong (π'Gr 2) (sym eq) ∙ shift 2 (Ω (Ω L)) ∙ shift 3 (Ω L) ∙ shift 4 L

    cut : {A : Pointed₀} → Exponent 2 (π'Gr 2 A) → (f : Q∙ →∙ A) →
      T.∥ f ∘∙ δ∙ ≡ const∙ _ _ ∥₁
    cut e f = Iso.fun ST.PathIdTrunc₀Iso
      (cong ST.∣_∣₂ (∙Π∘∙ 2 (idfun∙ Q∙) (idfun∙ Q∙) f
        ∙ cong₂ ∙Π (∘∙-idˡ f) (∘∙-idˡ f))
      ∙ sym (cong (·π' 2 ST.∣ f ∣₂) (π'-rUnit 2 ST.∣ f ∣₂)) ∙ e ST.∣ f ∣₂)

    small : (h : Q → U) → T.∥ ((a : Q) → h (δ a) ≡ refl) ∥₁
    small h = T.rec T.squash₁ (λ p → T.map (λ q a → cong (λ z → fst z a) q)
      (cut {L} at-three (h , p))) (Tr.rec T.squash₁ T.∣_∣₁
        (fst (isConnectedPath 1 (isConnectedSubtr 2 1
          (isConnectedPath 3 (sphereConnected 3) o o)) (h o) refl)))

module On (eta : EtaOnto) where
  abstract
    pair : (h : Q → Q → U) → T.∥ ((a b : Q) → h (δ a) (δ b) ≡ refl) ∥₁
    pair h = T.rec T.squash₁ (λ p → T.rec T.squash₁ (λ r → T.map
      (λ s a b → rUnit (h (δ a) (δ b)) ∙ cong (h (δ a) (δ b) ∙_) (cong sym (sym (p a)))
        ∙ cong (λ z → fst (fst z a) b) s)
      (cut {K} (exponent eta) ((λ a → N a ∘∙ δ∙) , r)))
      (cut {L} at-three (N o))) (small (λ a → h a o))
      where
      N : Q → Q∙ →∙ L
      N a = (λ b → h a b ∙ sym (h a o)) , rCancel (h a o)

    -- The comparison works for any family of path spaces equipped
    -- with a trivialization, in particular paths between loop products.
    choose : ∀ {ℓ} {A : Q → Q → Type ℓ} (E : (a b : Q) → A a b ≃ U) →
      (f g : (a b : Q) → A a b) → T.∥ ((a b : Q) → f (δ a) (δ b) ≡ g (δ a) (δ b)) ∥₁
    choose {A = A} E f g = T.rec T.squash₁ (λ p → T.map
      (λ q a b → let e = E (δ a) (δ b)
                 in sym (retEq e _) ∙ cong (invEq e) (p a b ∙ sym (q a b)) ∙ retEq e _)
      (pair (λ a b → fst (E a b) (g a b))))
      (pair (λ a b → fst (E a b) (f a b)))
