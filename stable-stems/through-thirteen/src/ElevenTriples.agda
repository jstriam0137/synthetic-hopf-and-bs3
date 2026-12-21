{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenTriples where

-- The marked 2- and 7-parts, and the common triple of the 3-part,
-- give an actual chart on the subgroup of index three.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm; π-comm)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StableStems.Range using (module Stem)
open import ElevenStability using (stabilize) renaming (Stable to G)
open import ElevenComplete using (Root; roots; module Seven; module Three; module Along; generator)
open import ElevenCanonical using (candidate)
import CubicGenerator as Low
import CyclicSubgroup
import SpectrumCharts

private
  module A = GroupStr (snd G)
  module D = Seven.Stable 0
  module Triple = Torsion G (π'-comm 22 {A = S₊∙ 13}) 3
  triple = fst Triple.scale

cubic : fst G
cubic = fst stabilize (fst Three.through Low.generator)

diagonal : fst G
diagonal = triple (fst candidate) A.· (cubic A.· triple D.element)

opaque
  common : (w : Root) → triple (generator candidate w) ≡ diagonal
  common w = IsGroupHom.pres· (snd Triple.scale) (fst candidate) _
    ∙ cong (triple (fst candidate) A.·_) (IsGroupHom.pres· (snd Triple.scale) _ D.element
      ∙ cong (A._· triple D.element) (sym (homPresℤ· stabilize (Three.x w) (pos 3))
        ∙ cong (fst stabilize) (Low.relation w)))

module Transfer {Y : Group₀} (c : Comm Y) (e : GroupEquiv G Y) where
  module Sub = CyclicSubgroup.Factor 166 2 503 refl Y c (fst (fst e) diagonal)
  private
    module Full = Along e

    opaque
      marked : (w : Root) → pos 3 ℤ[ Y ]· fst (fst (Full.marked candidate w)) (1 , tt)
        ≡ fst (fst e) diagonal
      marked w = cong (pos 3 ℤ[ Y ]·_) (Full.at-one candidate w)
        ∙ sym (homPresℤ· (GroupEquiv→GroupHom e) (generator candidate w) (pos 3))
        ∙ cong (fst (fst e)) (common w)

    extensions : T.∥ Sub.Extension ∥₁
    extensions = T.map (λ w → Full.marked candidate w , marked w) roots

  open Sub.Marked extensions public using (chart; mark)

module Stable (k : ℕ) = Transfer (π'-comm (k + 22)
  {A = S₊∙ (Stem.dimension 11 k)}) (Stem.stabilize 11 k)

module Spectrum (k : ℕ) = Transfer {Y = SpectrumCharts.G 11 k} (π-comm 9) (SpectrumCharts.from-base 11 k)
