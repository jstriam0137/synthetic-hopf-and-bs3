{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenThroughEleven where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import SuspensionComposition using (iterate)
import FifteenStructure as Stable

private module FifteenTwelfthChart where
  -- The marked ηκ-axis has a lift, so the James parity halves
  -- the long cyclic factor and leaves the other summands intact.
  open import Cubical.Foundations.Equiv using (invEq; secEq; retEq; isEquiv)
  import Cubical.Data.Empty
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import ThreeByThree using (Period)
  open import FifteenUpperKernel using (B₁₃)
  open import FifteenTwelfthPassage
  open import FourteenTwelfthColumn using (Null)
  open import FifteenStructure using (L; ηκ; A)
  import FifteenBinary as Base
  import ParityKernelChart
  import ExactChartUnder
  open IsGroupHom

  module P = ParityKernelChart.At 14 31 refl L Base.halves
    using (module For; Reduced; Whole; mark; short)
  module S = Stable.Sphere 0 using (chart)

  module Under (stable : isEquiv (fst up)) (null : Null) where
    passage : GroupEquiv B₁₃ A
    passage = (fst up , stable) , snd up

    module Marked (e : GroupEquiv Stable.Model A) (at-short : fst (fst e) Stable.mark ≡ ηκ) where
      thirteen : GroupEquiv Stable.Model B₁₃
      thirteen = compGroupEquiv e (invGroupEquiv passage)
      private
        module Kernel = ExactChartUnder.Under E₁₂ H injective J.suspends J.exact thirteen
          using (chart; marked; read)
        open Kernel using (read)
        a = fst (fst thirteen)
        abstract
          nontrivial : ((x : fst P.Whole) → isInKer read x) → Cubical.Data.Empty.⊥
          nontrivial h = nonzero null λ x → cong (fst H) (sym (secEq (fst thirteen) x))
            ∙ h (invEq (fst thirteen) x)

          ignored : isInKer read P.mark
          ignored = T.rec (ST.squash₂ _ _) (λ { (v , t) → cong (fst H)
            (cong (invEq (fst passage)) (at-short ∙ sym t) ∙ retEq (fst passage) (fst E₁₂ v))
            ∙ J.suspends v }) short

        module Shrink = P.For read (λ v → period (a v)) nontrivial ignored
          using (chart; controls; marked)

      twelve : GroupEquiv P.Reduced B₁₂
      twelve = compGroupEquiv Shrink.chart Kernel.chart
      eleven : GroupEquiv P.Reduced B₁₁
      eleven = compGroupEquiv twelve (invGroupEquiv step)

      abstract
        suspends : (x : fst P.Reduced) → fst E₁₁ (fst (fst eleven) x) ≡ fst (fst twelve) x
        suspends x = secEq (fst step) _
        short-twelve : fst E₁₂ (fst (fst twelve) P.short) ≡ a Stable.mark
        short-twelve = Kernel.marked (fst (fst Shrink.chart) P.short) ∙ cong a Shrink.marked
        short-thirteen : fst up (a Stable.mark) ≡ ηκ
        short-thirteen = secEq (fst passage) _ ∙ at-short

      abstract
        vanishes : {Z : Group₀} (f : GroupHom A Z) (small : (y : fst A) → Period 2 Z (fst f y)) →
          isInKer f ηκ → (x : fst B₁₂) → isInKer f (fst up (fst E₁₂ x))
        vanishes f small z x =
          let v = fst E₁₂ x
              u = invEq (fst thirteen) v
              t = secEq (fst thirteen) v
              g = compGroupHom (GroupEquiv→GroupHom thirteen) (compGroupHom up f)
          in cong (fst (compGroupHom up f)) (sym t)
            ∙ Shrink.controls g (λ w → small (fst up (a w)))
              (cong (fst f) short-thirteen ∙ z) u (cong (fst H) t ∙ J.suspends x)

    abstract
      vanishes : {Z : Group₀} (f : GroupHom A Z) (small : (y : fst A) → Period 2 Z (fst f y)) →
        isInKer f ηκ → (x : fst B₁₂) → isInKer f (fst up (fst E₁₂ x))
      vanishes {Z} f small z x = T.rec (GroupStr.is-set (snd Z) _ _)
        (λ { (e , p) → Marked.vanishes e p f small z x }) S.chart

      chart : T.∥ Σ[ h ∈ GroupEquiv P.Reduced B₁₂ ]
        fst (iterate 26 11 5) (fst (fst h) P.short) ≡ ηκ ∥₁
      chart = T.map (λ { (e , p) → Marked.twelve e p ,
        cong (fst up) (Marked.short-twelve e p) ∙ Marked.short-thirteen e p }) S.chart

open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import ChosenCharts using (C; _⊕_)
open import FifteenStructure using (L; ηκ)
open import FourteenUpperComplete using (twelve-ν)
import FifteenTwelfthPassage
module Middle = FifteenTwelfthChart using (module P; module Under)
import FifteenThroughThirteen as Last
import FifteenUpperClosed as Top
open IsGroupHom

module Lower = Middle.Under (snd (fst Last.stable)) twelve-ν
open Lower public using (chart)
Odd = C 3 ⊕ C 5
Small = (C 16 ⊕ C 2) ⊕ Odd
Large = (C 32 ⊕ C 2) ⊕ Odd

short : fst Small
short = ((0 , tt) , (1 , tt)) , GroupStr.1g (snd Odd)

module Via (odd : GroupEquiv Odd L) where
  private
    lo : GroupEquiv Small Middle.P.Reduced
    lo = GroupEquivDirProd idGroupEquiv odd
    hi : GroupEquiv Large Stable.Model
    hi = GroupEquivDirProd idGroupEquiv odd

  module At (e : GroupEquiv Stable.Model Stable.A) (p : fst (fst e) Stable.mark ≡ ηκ) where
    module M = Lower.Marked e p
    module U = Top.Charts (compGroupEquiv hi e)
    eleven = compGroupEquiv lo M.eleven
    twelve = compGroupEquiv lo M.twelve
    thirteen = compGroupEquiv hi M.thirteen
    open U public

    abstract
      marked : fst (iterate 26 11 5) (fst (fst twelve) short) ≡ ηκ
      marked = cong (λ z → fst (iterate 26 11 5) (fst (fst M.twelve) z))
          (≡-× refl (pres1 (snd odd)))
        ∙ cong (fst FifteenTwelfthPassage.up) M.short-twelve ∙ M.short-thirteen
