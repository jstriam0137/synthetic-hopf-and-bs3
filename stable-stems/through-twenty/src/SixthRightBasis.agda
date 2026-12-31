{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixthRightBasis where

-- The marked residue of ⟨α₁, α₁, 3⟩ at S⁹ remains primitive
-- after seven suspensions to S¹⁶.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupEquiv; invGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HigherStems.ScalarComposition using (degree)
open import HigherStems.SuspendedDegree using (ordinary-degree-class)
open import StableStems.Range using (module Stem)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import SuspensionComposition using (iterate)
open import ThirdStageRaise using (step)
open import BetaOne using (α₁)
open import SixthStageGenerator using (K; Primitive)
open import FifthRimGenerator using () renaming (K to K₀)
import RimResidueBasis as Initial
import HigherStems.Toda as Toda
import TodaPairRaise as Pair
import TodaSuspension
import BetaTriple
import BetaLive
import BetaResidue
open IsGroupHom

d = α₁ 11
a = α₁ 14
b = degree 21 3
module L = Toda.Bracket d a b

private
  module S = Stem 7
  module A = GroupStr (snd K₀)
  module B = Toda.Bracket (α₁ 5) (α₁ 8) (degree 15 3)
  module C = TodaSuspension.Between (α₁ 4) (α₁ 7) (degree 14 3)
  scale = Torsion.scale K₀ (π'-comm 15 {A = S₊∙ 10}) 3
  h = GroupEquiv→GroupHom (invGroupEquiv (S.step 0))
  e : GroupEquiv K₀ K
  e = compGroupEquiv (compGroupEquiv (S.step 1) (S.step 2))
    (compGroupEquiv (compGroupEquiv (S.step 3) (S.step 4)) (compGroupEquiv (S.step 5) (S.step 6)))

  abstract
    start : (u : BetaTriple.Candidate) → Initial.Primitive (A.inv (fst (iterate 15 8 1) (fst u)))
    start u z p = BetaLive.live (BetaResidue.computes u ∙ cong (fst BetaResidue.read)
      (sym (retEq (fst (S.step 0)) (fst u))
        ∙ cong (fst h) (sym (GroupTheory.invInv K₀ _) ∙ cong A.inv p ∙ sym (presinv (snd scale) z))
        ∙ homPresℤ· h (A.inv z) (pos 3))
      ∙ sym (multiply BetaResidue.G (fst h (A.inv z)) 80 3) ∙ S₀.period _)
      where
      open import StemSeven.Cyclic120 using (module Chart)
      open import MarkedSeventh using (seventh-stem)
      module S₀ = Chart 239 BetaResidue.G (seventh-stem 0)

    preserves : (x : fst K₀) → Initial.Primitive x → Primitive (fst (iterate 16 9 6) x)
    preserves x t z q = t (invEq (fst e) z) (sym (retEq (fst e) x)
      ∙ cong (invEq (fst e)) q ∙ homPresℤ· (GroupEquiv→GroupHom (invGroupEquiv e)) z (pos 3))

    two : (x : fst K₀) → B.Member x →
      Toda.Bracket.Member (α₁ 7) (α₁ 10) (degree 17 3) (fst (iterate 16 9 2) x)
    two = Pair.Twice.send (α₁ 5) (α₁ 8) (degree 15 3)
      (α₁ 6) (α₁ 9) (degree 16 3) (α₁ 7) (α₁ 10) (degree 17 3)
      (step 5) (step 8) (ordinary-degree-class 15 3) (step 6) (step 9) (ordinary-degree-class 16 3)

    four : (x : fst K₀) → B.Member x →
      Toda.Bracket.Member (α₁ 9) (α₁ 12) (degree 19 3) (fst (iterate 16 9 4) x)
    four x p = Pair.Twice.send (α₁ 7) (α₁ 10) (degree 17 3)
      (α₁ 8) (α₁ 11) (degree 18 3) (α₁ 9) (α₁ 12) (degree 19 3)
      (step 7) (step 10) (ordinary-degree-class 17 3) (step 8) (step 11) (ordinary-degree-class 18 3)
      (fst (iterate 16 9 2) x) (two x p)

    six : (x : fst K₀) → B.Member x → L.Member (fst (iterate 16 9 6) x)
    six x p = Pair.Twice.send (α₁ 9) (α₁ 12) (degree 19 3)
      (α₁ 10) (α₁ 13) (degree 20 3) d a b
      (step 9) (step 12) (ordinary-degree-class 19 3) (step 10) (step 13) (ordinary-degree-class 20 3)
      (fst (iterate 16 9 4) x) (four x p)

abstract
  basis : T.∥ Σ[ x ∈ fst K ] L.Member x × Primitive x ∥₁
  basis = T.map (λ u → _ , six _ (C.member-at (α₁ 5) (α₁ 8) (degree 15 3)
    (step 4) (step 7) (ordinary-degree-class 14 3) (fst u) (snd u)) ,
    preserves _ (start u)) BetaTriple.exists
