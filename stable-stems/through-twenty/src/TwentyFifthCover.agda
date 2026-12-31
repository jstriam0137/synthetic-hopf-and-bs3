{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentyFifthCover where

-- The comparison J₂(S⁴) → fib H₃ detects degree 24 modulo three.
-- The adjoining Hopf class is binary in π₂₅(S¹³), so the image
-- of J₂ also covers π₂₅(S⁵) modulo three.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom; compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.JamesReading using (module M)
open import SevenFibreHopf using (module Adj)
open import RelativeMultiple using (Killed)
open import FifthCubicInvariant using (James; Agreement; exists)
open import FifthCubicFibre using (Over; module At)
open import FibreCohomology using (down)
open import TernaryRelativeCover using (Covers; module Along)
import PrimeTransfer
import FifthCubicBridge as Bridge
import FibreComparisonStep
open IsGroupHom

G = π'Gr 24 (S₊∙ 5)
comm = π'-comm 23 {A = S₊∙ 5}
private module V = M.InDegree 23
r = V.realize

module Given (low : PrimeTransfer.Reduced 3 (π'Gr 22 M.stage))
  (kill : Killed 2 (π'Gr 24 (S₊∙ 13))) where
  private
    module U = Adj (S₊∙ 12)
    abstract
      small : Killed 2 (π'Gr 23 (Ω (S₊∙ 13)))
      small x = isoFunInjective (fst (U.adj 23)) _ _ (homPresℤ· (U.up 23) x (pos 2)
        ∙ kill _ ∙ sym (pres1 (snd (U.adj 23))))

    module On (h : James) (a : Agreement h) (s : Over h) (b : Bridge.On.Base h a s) where
      module B = Bridge.On.By h a s b
      module A = At h a s
      module F = B.F
      module D = FibreComparisonStep.At 3 19 B.j
        (isConnectedSubtr 4 1 (A.covers (pt F.fib))) (λ Y k →
          down Y 23 (down Y 24 (A.full₂₅ (pt F.fib) Y k)))
      module P = PrimeTransfer.Along 3 (π'-comm 21 {A = M.stage}) (π'-comm 21 {A = F.fib})
        D.f D.square low
      adj = GroupIso→GroupHom V.adj
      g = compGroupHom (F.fib→A 23) adj
      back = Iso.inv (fst V.adj)
      abstract
        doubles : (x : fst G) → isInIm g (pos 2 ℤ[ G ]· x)
        doubles x = T.map (λ { (v , t) → v , cong (fst adj) t
          ∙ homPresℤ· adj (back x) (pos 2) ∙ cong (pos 2 ℤ[ G ]·_) (Iso.sec (fst V.adj) x) })
          (F.Ker-A→B⊂Im-fib→A 23 _ (homPresℤ· (F.A→B 23) (back x) (pos 2) ∙ small _))

        covers : (x : fst G) → Covers r x
        covers x = Along.undouble comm r x (T.rec T.squash₁ (λ { (v , t) →
          subst (Covers r) t (Along.push comm g D.i r (λ u → cong (fst adj) (B.same 23 u))
            v (D.next P.reflect v)) }) (doubles x))
  abstract
    covers : (x : fst G) → Covers r x
    covers x = T.rec T.squash₁ (λ { (h , a) → T.rec T.squash₁
      (λ { (s , b) → On.covers h a s b x }) (Bridge.On.marked h a) }) exists
