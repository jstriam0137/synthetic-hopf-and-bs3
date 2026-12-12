{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.Result where

-- Public interface for the abstract calculation. The Hopf projection
-- and its spherical fibre are parameters throughout. The order-15
-- witness has no required relationship to this projection.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq; propBiimpl→Equiv)
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Relation.Nullary using (¬_; isProp¬)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Nat.Mod using (_mod_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Functions.Embedding using (_↪_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.FiniteFamilyBound using (isPropBound)
open import StemSeven.Synthesis public using (G; K; D₇; Projection; SphereFibre; Stem; StableStem;
  FibreCalculation; Size; Odd; stabilize; bridge; comparison-path; AtOne; OddTests; module SS)
open import StemSeven.Reduction using (module GG)
import StemSeven.Client as C
import StemSeven.Synthesis as S
import StemSeven.Eight as Eight
import StemSeven.Stable as St

module On (h : Projection) (s : SphereFibre h) where
  private
    module B = S.On h s
    module D = B.With (Eight.detect h s)
    module P = C.On h s
  open P public using (x; no-half; not-split; stable-calculation; mono; exact; onto;
    from-fibre-stable; to-fibre-stable; stable-generator; stable-specified-iff)
  σ = stabilize h
  Test = ¬ pos 120 ℤ[ K ]· σ ≡ SS.1g
  Remaining = Size × T.∥ Odd ∥₁ × Test

  abstract
    divides-eight : (m : ℕ) → pos m ℤ[ K ]· σ ≡ SS.1g → m mod 8 ≡ 0
    divides-eight = D.stable-divides

    first-eight : Fin 8 ↪ fst K
    first-eight = D.first-eight

    sixty : ¬ pos 60 ℤ[ K ]· σ ≡ SS.1g
    sixty = D.sixty

    to-stable : (m : ℕ) → pos m ℤ[ G ]· x ≡ GG.1g → pos m ℤ[ K ]· σ ≡ SS.1g
    to-stable m p = cong (pos m ℤ[ K ]·_) (sym (comparison-path h))
      ∙ sym (homPresℤ· (GroupEquiv→GroupHom bridge) x (pos m))
      ∙ cong (fst (fst bridge)) p ∙ IsGroupHom.pres1 (snd bridge)

    read-test : Test → B.Test
    read-test t p = t (to-stable 120 p)

    stable-test : B.Test → Test
    stable-test t p = t (sym (Cubical.Foundations.Equiv.retEq (fst bridge) _)
      ∙ cong (invEq (fst bridge)) (homPresℤ· (GroupEquiv→GroupHom bridge) x (pos 120)
        ∙ cong (pos 120 ℤ[ K ]·_) (comparison-path h) ∙ p ∙ sym (IsGroupHom.pres1 (snd bridge)))
      ∙ Cubical.Foundations.Equiv.retEq (fst bridge) GG.1g)

    -- No bound or extra detector is assumed by this equivalence.
    criterion : T.∥ StableStem ∥₁ ≃ Remaining
    criterion = propBiimpl→Equiv T.squash₁
      (isProp× (isPropBound 240 _) (isProp× T.squash₁ (isProp¬ _)))
      (λ e → let bd , odd , t = fst D.iff e in bd , odd , stable-test t)
      (λ { (bd , odd , t) → D.sufficient (bd , odd , read-test t) })

    specified : Remaining → OddTests K σ → AtOne K σ
    specified r = stable-generator (invEq criterion r)

  module Given (o : Odd) where
    private module L = D.Given o
    -- Exhibits 120 distinct classes before any size hypothesis.
    injection : Fin 120 ↪ fst G
    injection = L.lower

    module Bounded (bd : Size) where
      abstract
        period : pos 240 ℤ[ K ]· σ ≡ SS.1g
        period = to-stable 240 (L.Bounded.annihilated bd)

      module Finish (test : Test) where
        open L.Bounded.Finish bd (read-test test) public using
          (generator; equivalence; at-one; stable; fibre)
