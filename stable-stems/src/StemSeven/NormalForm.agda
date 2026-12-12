{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.NormalForm where

-- Explicit coordinates with respect to the supplied projection. The
-- parity-zero summand is the actual double suspension from π₁₄(S⁷).
open import Cubical.Foundations.Prelude
import Cubical.Foundations.Equiv
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fzero; fone)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Exact using (ker∈im)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Projection using (Projection; SphereFibre; G; D₇)
open import StemSeven.Parity using (double; χ)
open import StemSeven.SuspensionZero using (first; first-invariant)
import StemSeven.Carry as C
import StemSeven.Reduction as R
import StemSeven.Parity as P
import StemSeven.BoundarySuspension as BS
import StemSeven.Signs as Signs

module On (f : Projection) (s : SphereFibre f) where
  private
    module M = P.On f s
    module Q = R.On f s
    module B = BS.On f s
    module D = GroupStr (snd D₇)
    module T = GroupStr (snd (ℤGroup/ 2))
    module U = GroupStr (snd G)
    module Twice = Signs.At.Abelian G (π'-comm 14 {A = S₊∙ 9})

  open C.On G D₇ (π'-comm 14 {A = S₊∙ 9}) double χ M.mono M.exact Q.x M.hit public

  abstract
    -- The carry desuspends the signed Whitehead correction, with the
    -- precise sign already used in the period and generation calculation.
    correction : fst first carry ≡ Q.c
    correction = R.Detect.distinguishes _ _ (first-invariant carry) Q.normalized
      (read-carry ∙ sym Q.suspended)

    carry-boundary : Q.SD.Signed (fst (fst B.equivalence) carry) Q.b
    carry-boundary = subst (λ a → Q.SD.Signed (fst Q.∂ a) Q.b)
      (sym correction) Q.boundary

    -- In particular, any obstruction to halving the square also prevents
    -- the extension from splitting, since a split lift would halve carry.
    half-to-square : Signs.At.Half D₇ carry → R.SA.Half StemSeven.Projection.W.square
    half-to-square (d , p) = Q.half-up
      (Q.DB.half (Q.SD.reverse carry-boundary)
        (fst (fst B.equivalence) d ,
          sym (homPresℤ· (fst (fst B.equivalence) , snd B.equivalence) d (pos 2))
          ∙ cong (fst (fst B.equivalence)) p))

    twice-coordinate : decode (pos 2 ℤ[ G ]· Q.x) ≡ (fzero , carry)
    twice-coordinate = sym (cong decode read-carry)
      ∙ sym (cong decode (at-even carry))
      ∙ Cubical.Foundations.Equiv.retEq (fst equivalence) (fzero , carry)

    hopf-coordinate : decode Q.x ≡ (fone , 1π' 14)
    hopf-coordinate = sym (cong decode at-hopf)
      ∙ Cubical.Foundations.Equiv.retEq (fst equivalence) (fone , 1π' 14)

    -- Any odd involution would let us halve the carry inside D₇.
    no-odd-involution : R.NoHalf → (g : fst G) → fst χ g ≡ fone
      → pos 2 ℤ[ G ]· g ≡ U.1g → Empty.⊥
    no-odd-involution nh g odd null = PT.rec Empty.isProp⊥ impossible
      (ker∈im (M.exact diff) even)
      where
      open IsGroupHom
      diff : fst G
      diff = Q.x U.· U.inv g
      even : fst χ diff ≡ fzero
      even = pres· (snd χ) Q.x (U.inv g) ∙ cong₂ T._·_ M.hit
        (presinv (snd χ) g ∙ cong T.inv odd) ∙ T.·InvR fone
      two-diff : pos 2 ℤ[ G ]· diff ≡ fst double carry
      two-diff = pres· (snd Twice.twice) Q.x (U.inv g)
        ∙ cong ((pos 2 ℤ[ G ]· Q.x) U.·_)
          (presinv (snd Twice.twice) g ∙ cong U.inv null ∙ GroupTheory.inv1g G)
        ∙ U.·IdR _ ∙ sym read-carry
      impossible : (Σ[ d ∈ fst D₇ ] fst double d ≡ diff) → Empty.⊥
      impossible (d , p) = nh (half-to-square
        (d , isInjective→isMono double M.mono (homPresℤ· double d (pos 2)
           ∙ cong (pos 2 ℤ[ G ]·_) p ∙ two-diff)))

    not-split : R.NoHalf → (r : GroupHom (ℤGroup/ 2) G)
      → fst χ (fst r fone) ≡ fone → Empty.⊥
    not-split nh r odd = no-odd-involution nh (fst r fone) odd
      (sym (homPresℤ· r fone (pos 2)) ∙ IsGroupHom.pres1 (snd r))
