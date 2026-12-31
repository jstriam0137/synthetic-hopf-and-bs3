{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module AdemReference where

-- Normalize a degree-seven ambiguity on suspended RP∞. The result
-- is valid simultaneously on all spaces with the three stated primary
-- vanishings. No finiteness hypothesis on the test space is required.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool; false; true)
import SteenrodRightOne as Words
open import SteenrodOnClasses using (module AtClass)

private module SeventhAdemGap where
  -- Only Sq⁴ Sq² Sq¹ survives in degree seven above a class annihilated
  -- by Sq², Sq⁴ and Sq⁴ Sq¹.  We give a single coefficient independent
  -- of both the space and the input degree.

  open import Cubical.Data.Nat using (ℕ; suc)
  open import Cubical.Data.List.Base using ([]; _∷_; List)
  open import Cubical.Data.Unit using (Unit; tt)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Algebra.AbGroup.Base
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom)
  open import HopfInvariantOne.Algebra.AdmissibleWords using (Word; Admissible; degree)
  open import HopfInvariantOne.Algebra.BoundedAdmissibleCandidates using (Member; here; next; enumerates)
  import HopfInvariantOne.Algebra.AdemWordCancellation as Cancel
  open import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal using (output)
  open import AdamsTerms using (H; module At)
  import FreeBinaryFamily as Free
  open IsGroupHom

  private
    words : List Word
    words = (4 ∷ 2 ∷ 1 ∷ []) ∷ (5 ∷ 2 ∷ []) ∷ (6 ∷ 1 ∷ []) ∷ (7 ∷ []) ∷ []

    abstract
      classified : (w : Word) → Admissible w → degree w ≡ 7 → Member w words
      classified = enumerates 7

    All : (Word → Type) → List Word → Type
    All P [] = Unit
    All P (w ∷ ws) = P w × All P ws

    lookup : {P : Word → Type} {w : Word} {ws : List Word} → Member w ws → All P ws → P w
    lookup here z = fst z
    lookup (next i) z = lookup i (snd z)

    coefficient : Word → Bool
    coefficient (4 ∷ 2 ∷ 1 ∷ []) = true
    coefficient _ = false

    twice : (x : Bool) → AbGroupStr._+_ (snd Free.B) x x ≡ false
    twice true = refl
    twice false = refl

    chars = Words.Chart.extend 7 Free.B twice (λ t → coefficient (fst t))

  bit : fst (Words.V 7) → Bool
  bit = fst (fst chars)

  module On (X : Pointed₀) (n d : ℕ) (u : fst (H X n)) where
    private
      module A = At X using (module M; module R; module T; V; project; red-two; two)
      module S = AtClass X n u using (act; on-basis)
      module G = AbGroupStr (snd A.V)
      module V = AbGroupStr (snd (H X (suc d)))
      module R = Cancel.At.With A.V A.M.action A.two (fst (A.R.embed n) u)

    top : fst (H X (suc d))
    top = fst (A.project d) (R.value (4 ∷ 2 ∷ 1 ∷ []))

    read : Bool → fst (H X (suc d))
    read false = V.0g
    read true = top

    private
      product : (a b : Bool) → read (AbGroupStr._+_ (snd Free.B) a b) ≡ read a V.+ read b
      product false false = sym (V.+IdL _)
      product false true = sym (V.+IdL _)
      product true false = sym (V.+IdR _)
      product true true = sym (A.red-two (suc d) top)

      mapped : AbGroupHom (Words.V 7) (H X (suc d))
      mapped = compGroupHom (fst chars) (read , makeIsGroupHom product)

      Zero : Word → Type
      Zero w = R.value w ≡ G.0g

      after : (i : ℕ) {w : Word} → Zero w → Zero (i ∷ w)
      after i p = cong (fst (A.T.Sq i)) p ∙ pres1 (snd (A.T.Sq i))

      cancel : (w v : Word) → Cancel.normal-parity 3 (w ∷ v ∷ []) ≡ []
        → Zero v → Zero w
      cancel w v p q = sym (G.+IdR _) ∙ cong (R.value w G.+_) (sym (G.+IdR _ ∙ q))
        ∙ R.cancels 3 (w ∷ v ∷ []) p

    Killed : Word → Type
    Killed w = A.R.reduced-word n w u ≡ AbGroupStr.0g (snd (H X (output n w)))

    module With (two : Killed (2 ∷ [])) (four : Killed (4 ∷ []))
      (next-four : Killed (4 ∷ 1 ∷ [])) where
      private
        zero : (w : Word) → Killed w → Zero w
        zero w p = sym (A.R.word-agrees n w u) ∙ cong (fst (A.R.embed (output n w))) p
          ∙ pres1 (snd (A.R.embed (output n w)))

        out : (w : Word) → Zero w → fst (A.project d) (R.value w) ≡ V.0g
        out w p = cong (fst (A.project d)) p ∙ pres1 (snd (A.project d))

        Matches : Word → Type
        Matches w = fst (A.project d) (R.value w) ≡ read (coefficient w)

        abstract
          small : All Matches words
          small = refl ,
            out (5 ∷ 2 ∷ []) (after 5 (zero (2 ∷ []) two)) ,
            out (6 ∷ 1 ∷ []) (cancel (6 ∷ 1 ∷ []) (2 ∷ 4 ∷ 1 ∷ []) refl
              (after 2 (zero (4 ∷ 1 ∷ []) next-four))) ,
            out (7 ∷ []) (cancel (7 ∷ []) (3 ∷ 4 ∷ []) refl
              (after 3 (zero (4 ∷ []) four))) , tt

      abstract
        formula : (v : fst (Words.V 7)) → fst (S.act 7 d) v ≡ read (bit v)
        formula = Words.agreement {r = 7} {W = H X (suc d)} (S.act 7 d) mapped λ t →
          S.on-basis 7 d t ∙ lookup {P = Matches} (classified (fst t) (fst (snd t)) (snd (snd t))) small
          ∙ sym (cong read (snd chars t))

open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomRed; 0ₕ∙)
open import AdamsTerms using (module At)

import ProjectiveEighthPower as Eighth
open import SuspendedProjectiveClass using (K; line; Y; square; after-one)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)

U : Pointed₀
U = K 60

Y₀ : Pointed₀
Y₀ = Y 59

R : Y₀ →∙ U
R = line 59

Operation : Type
Operation = coHomRed 67 ℤ/2 U

universal : Operation
universal = Eighth.power 60 ∣ idfun∙ U ∣₂

Expansion : Type₁
Expansion = (w : Operation) → Σ[ v ∈ fst (Words.V 7) ] ((X : Pointed₀) (x : X →∙ U)
  → coHomFun∙ 67 x w ≡ fst (AtClass.act X 60 ∣ x ∣₂ 7 66) v)

module Test (X : Pointed₀) (x : X →∙ U) where
  private module A = At X using (module R; project; retract)
  module G = SeventhAdemGap.On X 60 66 ∣ x ∣₂

  abstract
    top : G.top ≡ Eighth.power 60 ∣ x ∣₂
    top = cong (fst (A.project 66)) (sym (A.R.word-agrees 60 (4 ∷ 2 ∷ 1 ∷ []) ∣ x ∣₂))
      ∙ A.retract 66 (Eighth.power 60 ∣ x ∣₂)

private
  module Projective = Test Y₀ R using (module G; top)
  module Known = Projective.G.With
    (cong ∣_∣₂ (square 59 2 (0 , refl)))
    (cong ∣_∣₂ (square 59 4 (2 , refl)))
    (cong ∣_∣₂ (after-one 59 4 (1 , refl))) using (formula)

  abstract
    reads : (b : Bool) → fst (Eighth.coordinate 59) (Projective.G.read b) ≡ b
    reads false = Eighth.reads-zero 59
    reads true = cong (fst (Eighth.coordinate 59)) Projective.top ∙ Eighth.reads 59

module With (expand : Expansion) where
  abstract
    normal : (X : Pointed₀) (x : X →∙ U)
      → SqRed⁺ 60 2 ∣ x ∣₂ ≡ 0ₕ∙ 62
      → SqRed⁺ 60 4 ∣ x ∣₂ ≡ 0ₕ∙ 64
      → SqRed⁺ 61 4 (SqRed⁺ 60 1 ∣ x ∣₂) ≡ 0ₕ∙ 65
      → (w : Operation) → coHomFun∙ 67 R w ≡ 0ₕ∙ 67
      → coHomFun∙ 67 x w ≡ 0ₕ∙ 67
    normal X x a b c w p = snd (expand w) X x ∙ G.With.formula a b c v
      ∙ cong G.read (sym (reads (SeventhAdemGap.bit v)) ∙ cong (fst (Eighth.coordinate 59))
        (sym (snd (expand w) Y₀ R ∙ Known.formula v) ∙ p) ∙ Eighth.reads-zero 59)
      where
      module G = Test.G X x
      v : fst (Words.V 7)
      v = fst (expand w)
