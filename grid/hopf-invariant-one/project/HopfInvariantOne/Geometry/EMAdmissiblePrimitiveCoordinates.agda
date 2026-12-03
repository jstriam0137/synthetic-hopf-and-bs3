{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMAdmissiblePrimitiveCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; discreteℕ; isSetℕ; snotz)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Relation.Nullary using (yes; no)
import Cubical.Data.Empty as E
import Cubical.Data.FinData as F
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; trivGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomGr)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.FiniteLexTriangularCoordinates as Triangular
import HopfInvariantOne.Algebra.SquarefreeBlockCoefficient as Block
import HopfInvariantOne.Algebra.HomogeneousScalarProbe as Graded
import HopfInvariantOne.Algebra.SquarefreeSingletonRead as Singleton
import HopfInvariantOne.Geometry.EMAdmissiblePrimitiveSliceCoordinates as Data

module At (k D : ℕ) where
  open Data.At k D public using (module W; Label; degree; B; X; value; Slice; pull; module Input; module In)
  private
    module G = Graded.At.For.Given Label degree (λ d → coHomGr d ℤ/2 B) (λ d → coHomGr d ℤ/2 X)
      pull value W.degree In.projective In.selected In.missing using (projective; universal; away; selected; missing)
  open G public using (projective; universal; selected; missing)
  zero-degree : (i : Label) (x : coHom 0 ℤ/2 X) → projective i 0 .fst x ≡ false
  zero-degree i = G.away i 0 snotz
  module BlockLabels = Block.At W.Fd.count using (match)
  private
    observe : Label → Label → Cubical.Data.Bool.Bool
    observe i j = universal i (value j .fst) .fst (value j .snd)
    module M = Singleton.At W.Fd.count observe selected missing using (reads; singleton)
  abstract
    reads : ∀ i j → projective i (value j .fst) .fst (pull (value j .fst) .fst (value j .snd)) ≡ BlockLabels.match i j
    reads = M.reads
    singleton : ∀ j i → projective i (value j .fst) .fst (pull (value j .fst) .fst (value j .snd)) ≡ BlockLabels.match j i
    singleton = M.singleton
