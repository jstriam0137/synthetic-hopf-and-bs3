{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.NineRunCell where

-- The restricted quadratic word class on the first pair is exactly
-- the collapse class. We use the degree-four group of R and that
-- collapse extends across the fifth cell to avoid a choice of sign.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; snotz)
open import Cubical.Data.Unit using (tt; Unit)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.Data.Empty as ⊥
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import StemSeven.PairCollapse using (inc; collapse)
open import StemSeven.EnhancedChain using (Enhanced)
open import StemSeven.MooreJamesCell using (R)
open import StemSeven.InitialPair using (class₂; equivalence₂; at-one₂)
import StemSeven.NineRunLift as Cell
import StemSeven.SeventhFactor as Top
import SyntheticGeometry.Cellular.HomotopyDimension as D

private
  K = coHomK 4
  u : S₊ 4 → K
  u = Tr.∣_∣ₕ
  Z = ℤGroup/ 2

module Small (E : GroupEquiv Z (coHomGr 4 R)) (u₀ : coHom 4 R)
  (one : fst (fst E) (1 , tt) ≡ u₀) where
  c = fst E
  zero : fst c (0 , tt) ≡ 0ₕ 4
  zero = IsGroupHom.pres1 (snd E)
  abstract
    nonzero : ¬ u₀ ≡ 0ₕ 4
    nonzero p = snotz (cong fst (sym (retEq c (1 , tt))
      ∙ cong (invEq c) (one ∙ p ∙ sym zero) ∙ retEq c (0 , tt)))

    choice : (x : coHom 4 R) → (x ≡ 0ₕ 4) ⊎ (x ≡ u₀)
    choice x = subst (λ y → (y ≡ 0ₕ 4) ⊎ (y ≡ u₀)) (secEq c x) (step (invEq c x))
      where
      step : (i : fst Z) → (fst c i ≡ 0ₕ 4) ⊎ (fst c i ≡ u₀)
      step = ℤ/2-elim {A = λ i → (fst c i ≡ 0ₕ 4) ⊎ (fst c i ≡ u₀)} (inl zero) (inr one)

    unique : (x : coHom 4 R) → ¬ x ≡ 0ₕ 4 → x ≡ u₀
    unique x nz with choice x
    ... | inl p = ⊥.rec (nz p)
    ... | inr p = p

module Init = Small equivalence₂ class₂ at-one₂
open Init public using (nonzero; unique)

private
  abstract
    step : (n : ℕ) {A B : Type₀} (i : S₊ n → A) (f : P.cofib i → B) →
      isConnectedFun (suc (suc n)) f → isConnectedFun (suc n) (f ∘ inc i)
    step n i f h = isConnectedComp f (inc i) (suc n) (isConnectedFunSubtr (suc n) 1 f h)
      (inrConnected _ (λ _ → tt) i (isConnected→isConnectedFun _ (sphereConnected n)))

module On (e : Enhanced) where
  open Enhanced e
  open Cell.On e using (X₄; X₇; g)
  X₅ = P.cofib a₄
  r₇ = g ∘ inc a₇
  r₅ = r₇ ∘ inc a₆ ∘ inc a₅
  j = r₅ ∘ inc a₄
  t₄ = coHomFun 4 j class₂
  private
    module Through (f : X₄ → K) (p : (x : S₊ 3) → f (P.inr x) ≡ 0ₖ 4) where
      h : S₊ 4 → K
      h north = f (P.inl tt)
      h south = 0ₖ 4
      h (merid x i) = (cong f (P.push x) ∙ p (a₃ x)) i
      q : (x : X₄) → f x ≡ h (collapse x)
      q (P.inl tt) = refl
      q (P.inr x) = p x
      q (P.push z i) j = compPath-filler (cong f (P.push z)) (p (a₃ z)) j i

    abstract
      c₅ : isConnectedFun 6 r₅
      c₅ = step 5 a₅ (r₇ ∘ inc a₆) (step 6 a₆ r₇ (step 7 a₇ g (Top.At.covers₈ e)))

      c₄ : isConnectedFun 5 j
      c₄ = step 4 a₄ r₅ c₅

      reflect : (x : coHom 4 R) → coHomFun 4 j x ≡ 0ₕ 4 → x ≡ 0ₕ 4
      reflect = ST.elim (λ _ → isProp→isSet (λ _ _ → funExt λ _ → ST.squash₂ _ _ _ _))
        λ f p → Iso.inv ST.PathIdTrunc₀Iso (T.map (λ q →
          funExt (Iso.inv (elim.isIsoPrecompose j 5
            (λ x → (f x ≡ 0ₖ 4) , Tr.isOfHLevelTrunc 6 _ _) c₄)
            (funExt⁻ q))) (Iso.fun ST.PathIdTrunc₀Iso p))

      detect : (x : coHom 4 R) → ¬ x ≡ 0ₕ 4 → coHomFun 4 j x ≡ t₄
      detect x nz = cong (coHomFun 4 j) (unique x nz)

      generated : ST.∣ u ∘ (collapse {u = a₃}) ∣₂ ≡ 0ₕ 4 → (x : coHom 4 X₄) → x ≡ 0ₕ 4
      generated p = ST.elim (λ _ → ST.isSetPathImplicit) (λ f →
        T.rec (ST.squash₂ _ _) (λ d →
          let module M = Through f d
              h = Tr.rec (Tr.isOfHLevelTrunc 6) M.h
          in Tr.rec (ST.squash₂ _ _) (λ z →
            cong ST.∣_∣₂ (funExt M.q) ∙ cong (ST.map (h ∘_)) p ∙ cong ST.∣_∣₂ (funExt λ _ → z))
            (fst (isConnectedPath 1 (isConnectedSubtr 2 3 (isConnectedKn 3))
              (h (0ₖ 4)) (0ₖ 4))))
          (D.sphere 3 (λ x → f (P.inr x) ≡ 0ₖ 4) (λ _ → isConnectedPath 4 (isConnectedKn 3) _ _)))

      essential : ¬ ST.∣ u ∘ (collapse {u = a₃}) ∣₂ ≡ 0ₕ {A = X₄} 4
      essential p = nonzero (reflect class₂ (generated p t₄))

  abstract
    calibration : (x : coHom 4 R) → ¬ x ≡ 0ₕ 4 →
      coHomFun 4 j x ≡ ST.∣ u ∘ (collapse {u = a₃}) ∣₂
    calibration x nz =
      let d = elim.isIsoPrecompose r₅ 6 (λ _ → K , Tr.isOfHLevelTrunc 6) c₅
          v : coHom 4 R
          v = ST.∣ Iso.inv d (u ∘ r₄) ∣₂
          eq : coHomFun 4 j v ≡ ST.∣ u ∘ (collapse {u = a₃}) ∣₂
          eq = cong ST.∣_∣₂ (cong (_∘ inc a₄) (Iso.sec d (u ∘ r₄)) ∙ funExt λ y → cong u (e₄ y))
          good : ¬ v ≡ 0ₕ 4
          good p = essential (sym eq ∙ cong (coHomFun 4 j) p)
      in detect x nz ∙ sym (detect v good) ∙ eq

