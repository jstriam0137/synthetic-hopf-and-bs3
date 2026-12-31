{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module IntegralFirstSquare where

-- Reduction of the integral Bockstein agrees with the first Steenrod
-- square. In positive stable degrees the operation space has one basis
-- word, and evaluating on the coefficient fibre determines its sign.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed

private module FirstSquareComparison where
  -- Reduction of the integral Bockstein agrees with the first Steenrod
  -- square. In positive stable degrees the operation space has one basis
  -- word, and evaluating on the coefficient fibre determines its sign.

  open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
  open import AdamsTerms using (H; module At)
  import SteenrodRightOne as Words

  private module FirstSquareCoefficient where
    -- In degree one the only possible nonzero operation is Sq¹.

    open import Cubical.Data.Bool using (Bool; true; false)
    open import Cubical.Data.Nat using (ℕ; suc)
    open import Cubical.Data.List using (List; []; _∷_)
    open import Cubical.Data.Unit using (Unit; tt)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.Algebra.AbGroup.Base
    open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom)
    open import HopfInvariantOne.Algebra.AdmissibleWords using (Word; Admissible; degree)
    open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
    open import HopfInvariantOne.Algebra.BoundedAdmissibleCandidates using (Member; here; next; enumerates)
    import FreeBinaryFamily as Free
    open import SteenrodOnClasses using (first; module AtClass)

    private
      twice : (x : Bool) → AbGroupStr._+_ (snd Free.B) x x ≡ false
      twice true = refl
      twice false = refl

      chars = Words.Chart.extend 1 Free.B twice (λ _ → true)

      classified : (w : Word) → Admissible w → degree w ≡ 1 → Member w ((1 ∷ []) ∷ [])
      classified = enumerates 1

      -- Eliminate membership over a variable list. The singleton case
      -- then computes without pattern matching on a fixed list index.
      AllOne : List Word → Type
      AllOne [] = Unit
      AllOne (w ∷ ws) = (w ≡ 1 ∷ []) × AllOne ws

      entry : {w : Word} {ws : List Word} → Member w ws → AllOne ws → w ≡ 1 ∷ []
      entry here h = fst h
      entry (next p) h = entry p (snd h)

      only : (t : BasisWord 1) → fst t ≡ 1 ∷ []
      only t = entry (classified (fst t) (fst (snd t)) (snd (snd t))) (refl , tt)

    module AtDegree (X : Pointed₀) (n : ℕ) (u : fst (H X n)) where
      module A = At X using (module R; project; red-two)
      module S = AtClass X n u using (act; on-basis)
      module V = AbGroupStr (snd (H X (suc n)))
      value = fst (first {X} n) u
      op = S.act 1 n

      private
        read : Bool → fst (H X (suc n))
        read false = V.0g
        read true = value

        product : (a b : Bool) → read (AbGroupStr._+_ (snd Free.B) a b) ≡ read a V.+ read b
        product false false = sym (V.+IdL _)
        product false true = sym (V.+IdL _)
        product true false = sym (V.+IdR _)
        product true true = sym (A.red-two (suc n) value)

        mapped : AbGroupHom (Words.V 1) (H X (suc n))
        mapped = compGroupHom (fst chars) (read , makeIsGroupHom product)

        abstract
          formula : (v : fst (Words.V 1)) → fst op v ≡ read (fst (fst chars) v)
          formula = Words.agreement {r = 1} {W = H X (suc n)} op mapped λ t →
            S.on-basis 1 n t ∙ cong (λ w → fst (A.project n) (A.R.Words.evaluate w (fst (A.R.embed n) u))) (only t)
              ∙ sym (cong read (snd chars t))

      abstract
        options : (v : fst (Words.V 1)) → (fst op v ≡ V.0g) ⊎ (fst op v ≡ value)
        options v = decide (fst (fst chars) v) (formula v)
          where
          decide : (b : Bool) → fst op v ≡ read b → (fst op v ≡ V.0g) ⊎ (fst op v ≡ value)
          decide true = inr
          decide false = inl

  open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc; +-zero)
  import Cubical.Data.Empty as Empty
  open import Cubical.HITs.SetTruncation using (∣_∣₂)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
  open import SteenrodOnClasses using (first)

  import BinaryBockstein

  module Degree (k : ℕ) where
    private
      n = suc k
      module B = BinaryBockstein.At n using (module I; nonzero; β)

    X = EM∙ ℤ/2 (suc n)
    open B public using (β)
    private
      y : fst (H X (suc (suc n)))
      y = ∣ B.I.s ∘∙ β ∣₂
      x : fst (H X (suc n))
      x = ∣ idfun∙ X ∣₂
      module D = FirstSquareCoefficient.AtDegree X (suc n) x using (module S; op; options; value)
      abstract
        conclude : (v : fst (Words.V 1)) → fst D.op v ≡ y →
          (fst D.op v ≡ 0ₕ∙ (suc (suc n))) ⊎ (fst D.op v ≡ D.value) → y ≡ D.value
        conclude v t (inl z) = Empty.rec (B.nonzero (sym t ∙ z))
        conclude v t (inr p) = sym t ∙ p

    Covers : (d : ℕ) → Type
    Covers d = (u : fst (H X (suc d))) → Σ[ v ∈ fst (Words.V 1) ] fst (D.S.act 1 d) v ≡ u

    abstract
      reads : Covers (n + 1) → ∣ B.I.s ∘∙ β ∣₂ ≡ fst (first {X} (suc n)) x
      reads onto = conclude (fst r) (snd r) (D.options (fst r))
        where
        r : Σ[ v ∈ fst (Words.V 1) ] fst D.op v ≡ y
        r = subst Covers (+-suc n 0 ∙ cong suc (+-zero n)) onto y

open import Cubical.Data.Nat using (ℕ; suc; +-suc; +-zero)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import AdamsTerms using (H)
open import SteenrodOnClasses using (first)
import BinaryBockstein
import RepresentedSteenrodBasis

module Degree (k : ℕ) where
  private
    n = suc k
    module B = BinaryBockstein.At n using (module I; β)
    module G = RepresentedSteenrodBasis.At n 1 (k , +-suc k 1 ∙ cong suc (+-suc k 0 ∙ cong suc (+-zero k)))
      using (inverse; onto)
  X = EM∙ ℤ/2 (suc n)
  open B public using (β)
  private
    x : fst (H X (suc n))
    x = ∣ idfun∙ X ∣₂
    module D = FirstSquareComparison.Degree k using (reads)

  abstract
    reads : ∣ B.I.s ∘∙ β ∣₂ ≡ fst (first {X} (suc n)) x
    reads = D.reads (λ u → G.inverse u , G.onto u)
