{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.BorelBidegreePages where

-- The integer-bidegree restriction of each finite Borel model page
-- has actual next page ker(d_out)/im(d_in), computed on cycle classes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.List using (List)
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import HopfInvariantOne.Comparison.GroupTools using (castHom)
open import HopfInvariantOne.Comparison.SpectralSequence using (Bidegree; forward; backward; forward-backward)
import HopfInvariantOne.Comparison.Homology as HC
import HopfInvariantOne.Algebra.SplitImageQuotient as Split
import HopfInvariantOne.Serre.BorelFiniteTensor as M
open import HopfInvariantOne.Serre.BorelGrading using (module Between; Grading; opposite)
open import HopfInvariantOne.Serre.BorelFactorDegrees using (Degrees; shift; δ; same)
import HopfInvariantOne.Serre.BorelTensorDegrees as Gr

module Construction (as : List ℕ) where
  module P (t : ℕ) = M.Page t as using (module P; module C)
  module G (t : ℕ) = Grading (Gr.grade t as) using (module In)
  module D (t : ℕ) = Degrees (Gr.all t as)
  module S (t : ℕ) (c : Bidegree) = G.In.Slice t c (P.C.double-zero t) using (group; include)
  Entry : ℕ → Bidegree → AbGroup ℓ-zero
  Entry = S.group
  elem≡ : ∀ {t c} {x y : Entry t c .fst} → x .fst ≡ y .fst → x ≡ y
  elem≡ = Σ≡Prop (λ _ → PT.squash₁)

  differential : ∀ t c → AbGroupHom (Entry t c) (Entry t (forward t c))
  differential t c .fst (x , px) = P.C.differential t .fst x , Between.extend-words
    (Gr.grade t as) (Gr.grade t as) (P.C.differential t) (shift (δ (suc t))) (D.d t) c x px
  differential t c .snd = makeIsGroupHom λ x y → elem≡ {t} {forward t c}
    (IsGroupHom.pres· (P.C.differential t .snd) (x .fst) (y .fst))

  cast-raw : ∀ t {v w} (e : v ≡ w) (x : Entry t v .fst)
    → castHom (Entry t) e .fst x .fst ≡ x .fst
  cast-raw t {v} = J (λ w e → (x : Entry t v .fst) → castHom (Entry t) e .fst x .fst ≡ x .fst)
    (λ x → cong fst (transportRefl x))
  incoming : ∀ t c → AbGroupHom (Entry t (backward t c)) (Entry t c)
  incoming t c = compGroupHom (differential t (backward t c)) (castHom (Entry t) (forward-backward t c))
  incoming-raw : ∀ t c (x : Entry t (backward t c) .fst) → incoming t c .fst x .fst ≡ P.C.differential t .fst (x .fst)
  incoming-raw t c x = cast-raw t (forward-backward t c) (differential t (backward t c) .fst x)
  square-zero : ∀ t c (x : Entry t (backward t c) .fst) → differential t c .fst (incoming t c .fst x)
    ≡ AbGroupStr.0g (Entry t (forward t c) .snd)
  square-zero t c x = elem≡ {t} {forward t c}
    (cong (P.C.differential t .fst) (incoming-raw t c x) ∙ P.C.differential-squared t (x .fst))
  stage : ∀ t c → HC.ShortComplex ℓ-zero
  stage t c = record { Incoming = Entry t (backward t c) ; Middle = Entry t c ; Outgoing = Entry t (forward t c)
                     ; incoming = incoming t c ; outgoing = differential t c ; square-zero = square-zero t c }

  module Next (t : ℕ) (c : Bidegree) where
    module H = HC.Construction (stage t c)
    private
      module C = P.C t
      module R = P.P t
      module A = AbGroupStr (M.Stage t as .snd)
      module T = GroupTheory (AbGroup→Group (M.Stage t as))
      d = C.differential .fst
      h = C.homotopy .fst
      i = R.include .fst
      p = R.read .fst
      dd = Gr.grade t as
      ee = Gr.grade (suc t) as
      read : AbGroupHom H.Cycles (Entry (suc t) c)
      read .fst ((x , hx) , closed) = p x , Between.extend-words dd ee R.read same (D.rd t) c x hx
      read .snd = makeIsGroupHom λ x y → elem≡ {suc t} {c} (IsGroupHom.pres· (R.read .snd) (x .fst .fst) (y .fst .fst))
      di : ∀ x → d (i x) ≡ A.0g
      di x = cong d (sym (cong i (R.retract x)) ∙ sym (R.projected (i x))) ∙ C.differential-projection (i x)
      section : AbGroupHom (Entry (suc t) c) H.Cycles
      section .fst (y , hy) = (i y , Between.extend-words ee dd R.include same (D.inc t) c y hy) , elem≡ {t} {forward t c} (di y)
      section .snd = makeIsGroupHom λ x y → H.cycle≡ (elem≡ {t} {c} (IsGroupHom.pres· (R.include .snd) (x .fst) (y .fst)))
      rem : H.Cycles .fst → Entry t (backward t c) .fst
      rem ((x , hx) , closed) = h x , Between.extend-words dd dd C.homotopy (shift (opposite (δ (suc t)))) (D.h t) c x hx
      kills : ∀ x → read .fst (H.boundaryHom .fst x) ≡ AbGroupStr.0g (Entry (suc t) c .snd)
      kills x = elem≡ {suc t} {c} (cong p (incoming-raw t c x) ∙ sym (R.retract (p (d (x .fst))))
        ∙ cong p (sym (R.projected (d (x .fst))) ∙ C.projection-differential (x .fst)) ∙ IsGroupHom.pres1 (R.read .snd))
      ret : ∀ y → read .fst (section .fst y) ≡ y
      ret y = elem≡ {suc t} {c} (R.retract (y .fst))
      decomposition : ∀ z → H.boundaryHom .fst (rem z) ≡ H.Zg._-_ z (section .fst (read .fst z))
      decomposition z@((x , hx) , closed) = H.cycle≡ (elem≡ {t} {c} (incoming-raw t c (rem z)
        ∙ sym (A.+IdR (d (h x))) ∙ cong (A._+_ (d (h x)))
          (sym (cong h (cong fst closed) ∙ IsGroupHom.pres1 (C.homotopy .snd)))
        ∙ C.contraction x ∙ cong (A._+_ x) (R.projected x ∙ T.invUniqueR (C.double-zero (i (p x))))))
      module Calc = Split.Construction (Entry t (backward t c)) H.Cycles (Entry (suc t) c)
        H.boundaryHom read section rem kills ret decomposition
    equivalence : AbGroupEquiv H.Homology (Entry (suc t) c)
    equivalence = Calc.equivalence
    on-class : ∀ z → equivalence .fst .fst (H.class z) .fst ≡ p (z .fst .fst)
    on-class z = refl
