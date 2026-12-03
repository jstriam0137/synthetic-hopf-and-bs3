{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMAdmissiblePrimitiveSliceCoordinates where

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
import HopfInvariantOne.Geometry.EMAdmissiblePrimitiveSlice as SliceData

module At (k D : ℕ) where
  open SliceData.At k D public using (module W; Label; degree; B; X; value; Slice; pull) renaming (module In to Input)
  module In (d : ℕ) where
    open Input d public using (class; projective-class)
    private
      module R = Triangular.At.Given (Input.order d) (Input.key d) (Input.distinct d) (coHomGr d ℤ/2 X)
        projective-class (Input.raw d) (Input.diagonal d) (Input.above d) using (corrected; selected; missing)
    projective : Slice d → AbGroupHom (coHomGr d ℤ/2 X) Scalars
    projective = R.corrected
    universal : Slice d → AbGroupHom (coHomGr d ℤ/2 B) Scalars
    universal i = compGroupHom (pull d) (projective i)
    selected : (i : Slice d) → projective i .fst (projective-class i) ≡ true
    selected = R.selected
    missing : (i j : Slice d) → (i .fst ≡ j .fst → E.⊥) → projective i .fst (projective-class j) ≡ false
    missing i j ne = R.missing i j (λ e → ne (cong fst e))

