{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.GeometricBarDualChainSquare where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; invGroupEquiv)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate using (binary)
import HopfInvariantOne.Algebra.FreeLeadingFormCoefficientChange as Bit
import HopfInvariantOne.Geometry.FiniteFreeLayerBarExtension as E
import HopfInvariantOne.Geometry.GeometricBarFormPullback as Pull
import HopfInvariantOne.Geometry.FiniteFullDualSecondPage as Full
import HopfInvariantOne.Geometry.FiniteIntrinsicAdamsPage as Cover
import HopfInvariantOne.Geometry.FullRelativeLayerEvaluation as Dual
import HopfInvariantOne.Geometry.CohomologyLayerComplex as C
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.ActualFreeBarHomCobar as Co
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G

private
  cast-boundary : (U V : ℕ → Type₀) (d : (q : ℕ) → U q → V (suc q))
    {i j : ℕ} (p : i ≡ j) (x : U i) → subst V (cong suc p) (d i x) ≡ d j (subst U p x)
  cast-boundary U V d {i} p x = J (λ j p → subst V (cong suc p) (d i x) ≡ d j (subst U p x))
    (substRefl (d i x) ∙ cong (d i) (sym (substRefl x))) p

module Window (base w : ℕ) (room : w ≤ base) where
  private module T = Stages.Window base w room using (Tower; Layer)
  module Pair {h : ℕ} {X : Pointed₀} (tower : T.Tower (2 + h) X) (range : G.Cutoffs) (s : ℕ) where
    private
      module L = T.Layer (tower .fst) using (obs; module S)
      module M = T.Layer (tower .snd .fst) using (obs; a; module S)
      module E₀ = E.Window.Row base w room (tower .fst) range s using (Values; module By)
      module E₁ = E.Window.Row base w room (tower .snd .fst) range (suc s) using (Values; module By)
      module Raw (q : ℕ) = C.Differential M.S.projection L.S.projection ℤ/2 q using (differential; module F; module Q)
      U V : ℕ → Type₀
      U q = coHomRed q ℤ/2 (Raw.F.Cofiber q)
      V q = coHomRed q ℤ/2 (Raw.Q.Cofiber q)
      delta : (q : ℕ) → U q → V (suc q)
      delta q = Raw.differential q .fst
      num : AbGroupHom Scalars ℤ/2
      num = GroupEquiv→GroupHom (invGroupEquiv binary)
    module From (v : E₀.Values) (z : E₁.Values) (n t : ℕ) (b : t ≤ w) (p : 3 + n ≡ M.a + t) where
      private
        module Top = E₀.By v t b using (extend)
        module Next = E₁.By z t b using (extend)
        module A = Pull.Window.Row.By.In base w room (tower .fst) range s v t b (suc n) (cong suc p) using (full; on-class)
        module B = Pull.Window.Row.By.In base w room (tower .snd .fst) range (suc s) z t b n p using (full; on-class)
        a : Dual.Layer.Coverage L.obs (suc n)
        a = Cover.Window.Single.complete base w room (tower .fst) (suc n) t b (cong suc p)
        b' : Dual.Layer.Coverage M.obs n
        b' = Cover.Window.Single.complete base w room (tower .snd .fst) n t b p
        module F = Full.Pair.In L.obs M.obs n a b' using (differential; on-class)
        module D = Dual.Layer M.obs n using (module F)
        module H = Bar.In range t using (B; differential)
        module BarStep = Co.In.Step range t s using (differential)
        module BitAt (l : ℕ) = Bit.At.Post (H.B l) (H.B (suc l)) num using (post)
      low : AbGroupHom (Co.In.Term.F.Forms range t s) (Dual.Layer.F.G L.obs (suc n))
      low = compGroupHom (BitAt.post s) A.full
      high : AbGroupHom (Co.In.Term.F.Forms range t (suc s)) D.F.G
      high = compGroupHom (BitAt.post (suc s)) B.full
      Chain : Type₀
      Chain = (x : U (M.a + t)) → H.differential s .fst (Next.extend .fst x) ≡ Top.extend .fst (delta (M.a + t) x)
      abstract
        square : Chain → (f : Co.In.Term.F.Forms range t s .fst) →
          F.differential .fst (low .fst f) ≡ high .fst (BarStep.differential .fst f)
        square chain f = D.F.equal _ _ λ x →
          F.on-class (low .fst f) x ∙ A.on-class (BitAt.post s .fst f) (delta (3 + n) x)
          ∙ cong (λ y → num .fst (f .fst .fst (Top.extend .fst y))) (cast-boundary U V delta p x)
          ∙ cong (λ y → num .fst (f .fst .fst y)) (sym (chain (subst U p x)))
          ∙ sym (B.on-class (BitAt.post (suc s) .fst (BarStep.differential .fst f)) x)
