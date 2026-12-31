{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyTenthIntegral where

-- The two projections are stabilization and the James invariant.
-- The entire second summand is canonical. A choice of the stable
-- generator supplies compatible cyclic charts on S⁹ and S¹⁰.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T

private module JointExactSplitting where
  -- For an exact sequence A → B → C and a second projection B → X
  -- identifying A with X, the two projections give a canonical chart.
  -- This form uses no choice of a lift of any generator of C.
  open import Cubical.Foundations.Equiv using (secEq; retEq; invEq)
  open import Cubical.Data.Sigma using (≡-×)
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.DirProd using (DirProd)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties
  open IsGroupHom

  module Along {A B C X : Group₀} (i : GroupHom A B) (p : GroupHom B C)
    (zero : (x : fst A) → isInKer p (fst i x))
    (exact : (x : fst B) → isInKer p x → isInIm i x)
    (onto : isSurjective p)
    (q : GroupHom B X) (e : GroupEquiv A X)
    (agree : (x : fst A) → fst (fst e) x ≡ fst q (fst i x)) where
    module U = GroupStr (snd B)
    module V = GroupStr (snd C)
    module W = GroupStr (snd X)
    pair : GroupHom B (DirProd X C)
    pair = (λ x → fst q x , fst p x) , makeIsGroupHom λ x y →
      ≡-× (pres· (snd q) x y) (pres· (snd p) x y)

    abstract
      injective : isInjective pair
      injective x t = T.rec (U.is-set _ _) (λ { (v , r) → sym r
        ∙ cong (fst i) (sym (retEq (fst e) v) ∙ cong (invEq (fst e))
          (agree v ∙ cong (fst q) r ∙ cong fst t ∙ sym (pres1 (snd e)))
          ∙ retEq (fst e) _) ∙ pres1 (snd i) }) (exact x (cong snd t))

      surjective : isSurjective pair
      surjective (x , y) = T.map (λ { (z , s) → let
        v = invEq (fst e) (x W.· W.inv (fst q z))
        in fst i v U.· z , ≡-×
          (pres· (snd q) (fst i v) z ∙ cong (W._· fst q z) (sym (agree v) ∙ secEq (fst e) _)
            ∙ sym (W.·Assoc _ _ _) ∙ cong (x W.·_) (W.·InvL _) ∙ W.·IdR _)
          (pres· (snd p) (fst i v) z ∙ cong₂ V._·_ (zero v) s ∙ V.·IdL _) }) (onto y)

    reads : GroupEquiv B (DirProd X C)
    reads = BijectionIsoToGroupEquiv (bijIso pair injective surjective)
    chart : GroupEquiv (DirProd X C) B
    chart = invGroupEquiv reads

    abstract
      first : (u : fst X) (v : fst C) → fst q (fst (fst chart) (u , v)) ≡ u
      first u v = cong fst (secEq (fst reads) (u , v))

      second : (u : fst X) (v : fst C) → fst p (fst (fst chart) (u , v)) ≡ v
      second u v = cong snd (secEq (fst reads) (u , v))

      source : (x : fst A) → fst i x ≡ fst (fst chart) (fst (fst e) x , V.1g)
      source x = sym (retEq (fst reads) (fst i x))
        ∙ cong (fst (fst chart)) (≡-× (sym (agree x)) (zero x))

private module TwentyTenthJames where
  -- The degree-thirty James invariant on S¹⁰, chosen by its cup lift.

  private module NineJamesSelection where
    -- The cup lift, with its two unit paths, lives in a connected
    -- space. Thus all set-valued coordinates of the resulting James
    -- map admit a specified value, compatible with the column estimates.
    open import Cubical.Foundations.Equiv
    open import Cubical.Foundations.Isomorphism using (isoToPath)
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.HITs.Sn using (sphereConnected)
    import Cubical.HITs.SetTruncation as S
    open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
    open import Cubical.ZCohomology.Base using (coHomK)
    open import NineLetterColumns using (encode; one; u; letter; James; Agreement)
    import JamesWordClasses
    import JamesWordDetection
    import JamesCupLift
    import SelectedJamesPairs

    private
      module W = JamesWordClasses.At 7
      open W using (Words; linear; quadratic; cubic)
      connected : isConnected 2 Words
      connected = subst (isConnected 2) (isoToPath (equivToIso encode))
        (isConnectedSubtr 2 8 (isConnectedPath 10 (sphereConnected 10) _ _))
      module Test = JamesWordDetection.At.Connected 7 connected
      module Cup = JamesCupLift.At 7
      abstract
        along : {X Y : Type₀} (e : X ≃ Y) (f : X → coHomK 18) (g : Y → coHomK 18) →
          S.∣ f ∘ invEq e ∣₂ ≡ S.∣ g ∣₂ → S.∣ f ∣₂ ≡ S.∣ g ∘ fst e ∣₂
        along e f g p = cong S.∣_∣₂ (funExt λ x → cong f (sym (retEq e x)))
          ∙ cong (S.map (_∘ fst e)) p

        pulls : (h : James) → Cup.Agreement encode u h →
          S.∣ u ∘ fst h ∣₂ ≡ S.∣ W.quadratic ∘ fst encode ∣₂
        pulls h p = along encode (u ∘ fst h) W.quadratic
          (Test.two (u ∘ fst h ∘ invEq encode) W.quadratic
            (λ x y → snd p x y ∙ sym (W.two x y)))

        compare : (h : James) → Cup.Agreement encode u h → Agreement h
        compare h p = fst p , pulls h p

      module Pick = SelectedJamesPairs.At.With 7 encode one u letter

    module At {Z : Type₀} (set : isSet Z) (f : (h : James) → Agreement h → Z) where
      private module V = Pick.Value set (λ h a → f h (compare h a))
      open V public using (value)
      abstract
        possible : T.∥ Σ[ h ∈ James ] Σ[ a ∈ Agreement h ] value ≡ f h a ∥₁
        possible = T.map (λ { (h , p , e) → h , compare h p , e }) V.possible

  open import Cubical.Foundations.HLevels using (isPropΠ)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Homotopy.Group.Base using (π'Gr)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties using (isSetGroupHom)
  open import TwentyRimTransfer using (A)
  open import TwentyNineTransfer using (E₉; module On)

  Y = π'Gr 29 (S₊∙ 19)
  private module S = NineJamesSelection.At isSetGroupHom On.H₁₀

  H₁₀ : GroupHom (A 10) Y
  H₁₀ = S.value

  abstract
    onto : isSurjective H₁₀
    onto = T.rec (isPropΠ λ _ → T.squash₁)
      (λ { (h , p , t) → subst isSurjective (sym t) (On.onto h p) }) S.possible

    zero : (x : fst (A 9)) → isInKer H₁₀ (fst E₉ x)
    zero x = T.rec (GroupStr.is-set (snd Y) _ _) (λ { (h , p , t) →
      cong (λ j → fst j (fst E₉ x)) t ∙ On.annihilate h p x }) S.possible

    exact : (x : fst (A 10)) → isInKer H₁₀ x → isInIm E₉ x
    exact x e = T.rec T.squash₁ (λ { (h , p , t) →
      On.Exact.exact h p x (sym (cong (λ j → fst j x) t) ∙ e) }) S.possible

open import Cubical.Foundations.Equiv using (secEq)
open import Cubical.Data.Fin.Base using (fzero; fone)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import StemSeven.CoprimeSplit using (product)
open import ChosenCharts using (C; _⊕_; module All)
open import RimProjection using (complete)
open import SuspensionThrough using (split)
open import TwentyRimTransfer using (A)
open import KappaNuSquare using (X)
open import TwentyNinthFourth using (high)
open import TwentyNinthStable using (equivalence)
open import TwentyNineTransfer using (E₉)
open import TwentyTenthRise using (up)
open TwentyTenthJames using (Y; H₁₀; zero; exact; onto)

import IndexedSuspensions as I
open IsGroupHom

private
  abstract
    agree : (x : fst (A 9)) → fst high x ≡ fst up (fst E₉ x)
    agree x = I.Classes.unpack 65 45 _ _ (split 28 8 1 36 x)

module Joint = JointExactSplitting.Along E₉ H₁₀ zero exact onto up equivalence agree
open Joint public using (chart; reads) renaming (first to stable; second to hopf; source to suspends)

eleven : GroupEquiv (C 504) Y
eleven = All.eleven complete 6

Model = C 24 ⊕ C 504
summand : GroupEquiv (X ⊕ C 504) (A 10)
summand = compGroupEquiv (product idGroupEquiv eleven) chart

axis = fst (fst summand) (GroupStr.1g (snd X) , fone)
abstract
  axis-stable : isInKer up axis
  axis-stable = stable _ _

  axis-hopf : fst H₁₀ axis ≡ fst (fst eleven) fone
  axis-hopf = hopf _ _

module With (e : GroupEquiv (C 24) X) where
  nine : GroupEquiv (C 24) (A 9)
  nine = compGroupEquiv e (invGroupEquiv equivalence)

  ten : GroupEquiv Model (A 10)
  ten = compGroupEquiv (product e eleven) chart

  abstract
    ninth : (a : fst (C 24)) → fst high (fst (fst nine) a) ≡ fst (fst e) a
    ninth a = secEq (fst equivalence) (fst (fst e) a)

    suspension : (a : fst (C 24)) →
      fst E₉ (fst (fst nine) a) ≡ fst (fst ten) (a , fzero)
    suspension a = suspends (fst (fst nine) a)
      ∙ cong₂ (λ x y → fst (fst chart) (x , y)) (ninth a) (sym (pres1 (snd eleven)))

    first : (a : fst (C 24)) (b : fst (C 504)) →
      fst up (fst (fst ten) (a , b)) ≡ fst (fst e) a
    first a b = stable _ _

    second : (a : fst (C 24)) (b : fst (C 504)) →
      fst H₁₀ (fst (fst ten) (a , b)) ≡ fst (fst eleven) b
    second a b = hopf _ _

    generator : fst (fst ten) (fzero , fone) ≡ axis
    generator = cong (λ z → fst (fst chart) (z , fst (fst eleven) fone)) (pres1 (snd e))
