{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.NineRunExcision where

-- A common excision lemma for the three inclusions. All maps can
-- be unpointed. The quotient can be replaced by any equivalent type.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEq; retEq; fiber)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _∸_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Susp using (Susp; Susp∙; Susp^'; north; suspFun; suspFunComp; congSuspEquiv)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; Ωσ→suspMap; suspMapΩ-connected)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.CircleExponents using (Exponent)
open import StemSeven.PairCollapse using (inc)
import HopfInvariantOne.Geometry.SuspensionCofiber as SC
import SyntheticGeometry.Cellular.HomotopyDimension as Dim

up : (k : ℕ) {A B : Type₀} → (A → B) → Susp^' k A → Susp^' k B
up zero f = f
up (suc k) f = suspFun (up k f)

abstract
  compose : (k : ℕ) {A B C : Type₀} (g : B → C) (f : A → B) →
    up k (g ∘ f) ≡ up k g ∘ up k f
  compose zero g f = refl
  compose (suc k) g f = cong suspFun (compose k g f) ∙ suspFunComp (up k g) (up k f)

  quotient : (k : ℕ) {A B C : Type₀} (i : A → B) →
    P.cofib i ≃ C → P.cofib (up k i) ≃ Susp^' k C
  quotient zero i e = e
  quotient (suc k) i e =
    compEquiv (fst (SC.Construction.equivalence (up k i))) (congSuspEquiv (quotient k i e))

  c-up : (k n : ℕ) {A : Type₀} → isConnected n A → isConnected (k + n) (Susp^' k A)
  c-up zero n p = p
  c-up (suc k) n p = isConnectedSusp (k + n) (c-up k n p)

  cf-up : (k n : ℕ) {A B : Type₀} (i : A → B) → isConnectedFun n i → isConnectedFun (k + n) (up k i)
  cf-up zero n i p = p
  cf-up (suc k) n i p = isConnectedSuspFun (up k i) (k + n) (cf-up k n i p)

  up-exp : (m n k : ℕ) → 1 ≤ ((suc m + suc m) ∸ suc n) → {X : Pointed₀} →
    isConnected (suc (suc m)) (typ X) → Exponent k (π'Gr n X) →
    Exponent k (π'Gr (suc n) (Susp∙ (typ X)))
  up-exp m n k c {X} cx ex = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
    T.rec (ST.squash₂ _ _) (λ { (g , p) →
      let E = suspMapπ'Hom {A = X} n in
      cong (pos k ℤ[ π'Gr (suc n) (Susp∙ (typ X)) ]·_) (sym (cong ST.∣_∣₂ p))
        ∙ sym (homPresℤ· E ST.∣ g ∣₂ (pos k)) ∙ cong (fst E) (ex _) ∙ IsGroupHom.pres1 (snd E) })
      (isConnectedSuc→isSurjection {n = 0} (isConnectedFun≤ 1 _ _ c h) f)
    where
    h : isConnectedFun ((suc m + suc m) ∸ suc n) (suspMap {A = X} n)
    h = transport (λ i → isConnectedFun ((suc m + suc m) ∸ suc n) (Ωσ→suspMap {A = X} n i))
      (suspMapΩ-connected m (suc n) {A = X} cx)

Null : (n : ℕ) → Type₀ → Type₀
Null n A = (y : S₊ (suc n) → A) (b : A) → T.∥ y ≡ (λ _ → b) ∥₁

abstract
  contract : (n : ℕ) {A : Pointed₀} → isConnected 2 (typ A) →
    ((x : π' (suc n) A) → x ≡ 1π' _) → Null n (typ A)
  contract n {A} ca kill y b = Tr.rec T.squash₁ (λ p →
    Tr.rec T.squash₁ (λ q → T.map (λ h → cong fst h ∙ funExt (λ _ → q))
      (Iso.fun (ST.PathIdTrunc₀Iso {a = y , p} {b = const∙ _ A}) (kill ST.∣ y , p ∣₂)))
      (fst (isConnectedPath 1 ca (pt A) b)))
    (fst (isConnectedPath 1 ca (y (ptSn (suc n))) (pt A)))

  move-exp : (n k : ℕ) {A B : Type₀} → A ≃ B → isConnected 2 B →
    (b : B) → Exponent k (π'Gr n (B , b)) →
    (a : A) → Exponent k (π'Gr n (A , a))
  move-exp n k {A} {B} e cb b ex =
    subst (λ X → (a : X) → Exponent k (π'Gr n (X , a))) (sym (ua e))
      (λ a x → Tr.rec (ST.squash₂ _ _) (λ p →
        subst (λ y → Exponent k (π'Gr n (B , y))) p ex x)
        (fst (isConnectedPath 1 cb b a)))

Through : {A B : Type₀} (n : ℕ) (i : A → B) (y : S₊ n → B) → Type₀
Through {A} n i y = T.∥ Σ[ z ∈ (S₊ n → A) ] i ∘ z ≡ y ∥₁

module BM (m n d : ℕ) {A B : Type₀} (i : A → B)
  (ca : isConnected (suc m) A) (ci : isConnectedFun (suc n) i) (c : suc d ≤ m + n) where
  private
    module M = BlakersMassey□ (λ (_ : A) → tt) i m n (isConnected→isConnectedFun _ ca) ci
  abstract
    pull : (y : S₊ d → B) → ((x : S₊ d) → Path (P.cofib i) (P.inr (y x)) (P.inl tt)) → Through d i y
    pull y p = T.map (λ h → (λ x → fst (h x)) , funExt λ x → cong (snd ∘ fst) (snd (h x)))
      (Dim.sphere d (λ x → fiber M.toPullback ((tt , y x) , q x))
        (λ x → isConnectedFun≤ _ _ _ c M.isConnected-toPullback ((tt , y x) , q x)))
      where
      q : (x : S₊ d) → Path (P.cofib i) (P.inl tt) (P.inr (y x))
      q x = sym (p x)

    factor : {C : Type₀} (e : P.cofib i ≃ C) → (y : S₊ d → B) →
      T.∥ fst e ∘ inc i ∘ y ≡ (λ _ → fst e (P.inl tt)) ∥₁ → Through d i y
    factor e y = T.rec T.squash₁ λ p → pull y
      (λ x → sym (retEq e _) ∙ cong (invEq e) (funExt⁻ p x) ∙ retEq e _)

