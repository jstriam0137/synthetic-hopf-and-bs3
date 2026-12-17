{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimThree where

-- Compare π₁₄(S³) directly with π₁₅(J₂(S⁴)) at every odd prime.
-- The Hopf projection contributes only two-torsion in this degree.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.FourthStem using (q; chart)
open import StemSeven.TorsionTransfer using (eight; sixteen; module At)
open import StemThree.TwoPrimaryReadout using (multiply)
open import RimFifteen using (enter; G; H)
import StemSeven.JamesReading as J
import StemSeven.JamesCoordinates as Coordinate
import UnstableQuaternion as Split
import SevenAlgebra

D = π'Gr 13 (S₊∙ 3)
module C = Coordinate.On q chart 13
E₃ = C.E
lift : GroupHom D H
lift = compGroupHom E₃ enter

private
  open IsGroupHom
  module A = Split.Given q chart 13
  e = fst A.splitting
  s = GroupEquiv→GroupHom A.splitting
  module K = GroupStr (snd G)

  abstract
    twice : (x : fst G) → Σ[ d ∈ fst D ] fst E₃ d ≡ pos 2 ℤ[ G ]· x
    twice x = let t = invEq e x
                  d = pos 2 ℤ[ D ]· snd t
              in d , sym (A.formula (1π' 15) d ∙ cong (K._· fst E₃ d) (pres1 (snd A.post))
                         ∙ K.·IdL _)
                   ∙ cong (fst e) (λ i → SevenAlgebra.source (fst t) (~ i) , d)
                   ∙ homPresℤ· s t (pos 2) ∙ cong (pos 2 ℤ[ G ]·_) (secEq e x)

abstract
  kernel : (x : fst D) → isInKer lift x → pos 8 ℤ[ D ]· x ≡ 1π' 14
  kernel x p = C.injective _ (cong (fst C.∂)
    (homPresℤ· E₃ x (pos 8) ∙ RimFifteen.kernel (fst E₃ x) p)
    ∙ pres1 (snd C.∂))

  cover : (y : fst H) → isInIm lift (pos 16 ℤ[ H ]· y)
  cover y = T.map (λ { (x , t) → fst (twice x) , cong (fst enter) (snd (twice x))
      ∙ homPresℤ· enter x (pos 2) ∙ cong (pos 2 ℤ[ H ]·_) t ∙ sym (multiply H y 2 8) })
    (RimFifteen.cover y)

module Odd (r : ℕ) where
  module Torsion = At (π'-comm 12 {A = S₊∙ 3}) (π'-comm 13 {A = J.stage}) lift (suc (2 · r))
  module Detect = Torsion.Kernel 8 (eight r) kernel
  module Equivalence = Detect.Cover 16 (sixteen r) cover

module Three = Odd 1
