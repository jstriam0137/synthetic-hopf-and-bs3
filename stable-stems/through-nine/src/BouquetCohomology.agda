{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BouquetCohomology where

-- The leading-letter comparison need only be tested on components in
-- each degree. Delooping once makes all tests ordinary pullbacks along
-- the same map of bouquets, so the cohomology embedding lemma applies.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Functions.Embedding using (isEmbedding)
open import Cubical.Data.Nat using (ℕ; zero; suc; _·_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Bouquet.Base
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSusp)
import Cubical.HITs.Truncation as T
open import Cubical.Homotopy.Connected using (module elim; isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
import Cubical.HITs.SetTruncation as S
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom≅coHomRed)
open import JamesRestriction using (U; V; module Extend)
open import PointedEmbedding using (based-embedding)
import BouquetComparison as B
import CohomologyEmbedding as C
import OddJames
import OddProduct

private
  forget : (X : Pointed₀) (A : AbGroup ℓ-zero) (n : ℕ) →
    S.∥ X →∙ EM∙ A (suc n) ∥₂ ≃ S.∥ (typ X → EM A (suc n)) ∥₂
  forget X A n = invEquiv (fst (coHom≅coHomRed n A X))

  set-map : {X Y : Type₀} (f : X → Y) → isEquiv f → S.∥ X ∥₂ ≃ S.∥ Y ∥₂
  set-map f e = isoToEquiv (S.setTruncIso (equivToIso (f , e)))

  constant-on : {X Z : Type₀} → isSet Z → (g : Bouquet X → Z) → (z : Bouquet X) → g base ≡ g z
  constant-on c g base = refl
  constant-on c g (loop x i) = isProp→PathP (λ j → c (g base) (g (loop x j))) refl refl i

module On (h : U → V) (A : AbGroup ℓ-zero) where
  module P = C.On (B.map h) A

  source target : ℕ → Type₀
  source = λ n → S.∥ (V → S₊ 2 → EM A n) ∥₂
  target = λ n → S.∥ (U → EM A n) ∥₂

  column : (n : ℕ) → source n → target n
  column n = S.map (Extend.compare A n h)

  private
    -- Freudenthal already gives the full comparison in low degrees.
    low : (n : ℕ) → isOfHLevel 4 (EM A n) → isEquiv (column n)
    low n level = snd (set-map (Extend.compare A n h)
      (lCancelIsEquiv restrict (Extend.compare A n h)
        (subst isEquiv (sym triangle) (isoToIsEquiv diagonal)) connected))
      where
      Y = EM A n
      σ = toSusp (S₊∙ 2)
      restrict : (U → Y) → S₊ 2 → Y
      restrict g x = g (σ x)
      connected : isEquiv restrict
      connected = elim.isEquivPrecompose σ 4 (λ _ → Y , level)
        (isConnectedσ 1 {A = S₊∙ 2} (sphereConnected 2))
      diagonal : Iso (V → S₊ 2 → Y) (S₊ 2 → Y)
      Iso.fun diagonal t x = t (h (σ x)) x
      Iso.inv diagonal g _ = g
      Iso.sec diagonal g = refl
      Iso.ret diagonal t = funExt λ v → funExt λ x →
        cong (T.rec level (λ z → t z x)) (isContr→isProp
          (isConnectedSubtr 4 1 (isConnectedPath 5 (sphereConnected 5) _ _))
          T.∣ h (σ x) ∣ₕ T.∣ v ∣ₕ)
      triangle : restrict ∘ Extend.compare A n h ≡ Iso.fun diagonal
      triangle = funExt λ t → funExt λ x → Extend.letter A n (t (h (σ x))) x

  degree-zero : isEquiv (column 0)
  degree-zero = low 0 (isOfHLevelPlus 2 (hLevelEM A 0))

  degree-two : isEquiv (column 2)
  degree-two = low 2 (hLevelEM A 2)

  -- Level zero is independent of h. The spaces of indices do not
  -- need to be sets or even connected.
  private
    base-iso : Iso (Bouquet B.I₂ → EM A 0) (Bouquet U → EM A 0)
    Iso.fun base-iso = P.R 0
    Iso.inv base-iso g _ = g base
    Iso.sec base-iso g = funExt (constant-on (hLevelEM A 0) g)
    Iso.ret base-iso g = funExt (constant-on (hLevelEM A 0) g)

    module Degree (n : ℕ) where
      module M = B.On A n h
      input = compEquiv (set-map M.input M.inputs) (forget (Bouquet∙ B.I₂) A n)
      output = compEquiv (set-map M.output M.outputs) (forget (Bouquet∙ U) A n)

      natural : P.H (suc n) ∘ fst input ≡ fst output ∘ column n
      natural = funExt (S.elim (λ _ → S.isSetPathImplicit) λ t →
        cong S.∣_∣₂ (cong fst (M.square t)))

      iso-column : isEquiv (column n) → isEquiv (P.H (suc n))
      iso-column e = rCancelIsEquiv (P.H (suc n)) (fst input)
        (subst isEquiv (sym natural) (snd (compEquiv (column n , e) output))) (snd input)

      mono-column : ((x y : source n) → column n x ≡ column n y → x ≡ y) → P.Injective (suc n)
      mono-column mono x y e = sym (secEq input x) ∙ cong (fst input)
        (mono (invEq input x) (invEq input y)
          (isoFunInjective (equivToIso output) _ _
            (sym (funExt⁻ natural (invEq input x)) ∙ cong (P.H (suc n)) (secEq input x)
              ∙ e ∙ sym (cong (P.H (suc n)) (secEq input y)) ∙ funExt⁻ natural (invEq input y))))
        ∙ secEq input y

  Below : ℕ → Type₀
  Below zero = isEquiv (column 0)
  Below (suc n) = Below n × isEquiv (column (suc n))

  Test : Type₀
  Test = Below 10 × ((x y : source 11) → column 11 x ≡ column 11 y → x ≡ y)

  Even : Type₀
  Even = isEquiv (column 4) × isEquiv (column 6)
       × isEquiv (column 8) × isEquiv (column 10)

  abstract
    odd : (k : ℕ) → isEquiv (column (suc (k · 2)))
    odd k = isoToIsEquiv (iso (column (suc (k · 2))) (λ _ → fst c)
      (λ _ → isContr→isProp (OddJames.On.three A k) _ _) (snd c))
      where
      c : isContr (source (suc (k · 2)))
      c = OddProduct.product V A (OddJames.On.five A) k

    assemble : Even → Test
    assemble (b , c , d , e) =
      ((((((((((degree-zero , odd 0) , degree-two) , odd 1) , b) , odd 2) , c) , odd 3) , d) , odd 4) , e)
      , λ x y _ → isContr→isProp (OddProduct.product V A (OddJames.On.five A) 5) x y

  private
    all : (n : ℕ) → Below n → P.All (suc n)
    all zero e = isoToIsEquiv (S.setTruncIso base-iso) , Degree.iso-column 0 e
    all (suc n) (p , e) = all n p , Degree.iso-column (suc n) e

  abstract
    embedding : Test → isEmbedding (Extend.compare A 11 h)
    embedding (p , q) = B.On.descend A 11 h
      (based-embedding base (B.map h) (EM∙ A 12)
        (P.embed 12 (all 10 p , Degree.mono-column 11 q)))
