{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeMatchDecode where

-- Discard the upper coordinates of the comparison. The only
-- marking needed here is the restriction on the octonionic axis.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import SuspendedProjectiveClass using (K)
open IsGroupHom
open import PointwiseAdem using (E)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.SetTruncation using (∥_∥₂)
open import MarkedProbeRows using (b; target)
open import MarkedHighNull using (B)
import MarkedSecondLayer as Layer
import MarkedAxisPath as Axis
import EMLoopEntry

module D3 = EMLoopEntry.Slot 49 using (PathTo; decode; code; same; route; pass; action)
slot3 : (B →∙ Ω Layer.H) → typ B → typ (Ω (K 52))
slot3 f x j = fst f x j (0 , tt)
module D4 = EMLoopEntry.Slot 50 using (PathTo; decode; code; same; route; pass; action)
slot4 : (B →∙ Ω Layer.H) → typ B → typ (Ω (K 53))
slot4 f x j = fst f x j (1 , tt)
module D5 = EMLoopEntry.Slot 51 using (PathTo; decode; code; same; route; pass; action)
slot5 : (B →∙ Ω Layer.H) → typ B → typ (Ω (K 54))
slot5 f x j = fst f x j (2 , tt)
module D6 = EMLoopEntry.Slot 57 using (PathTo; decode; code; same; route; pass; action)
slot6 : (B →∙ Ω Layer.H) → typ B → typ (Ω (K 60))
slot6 f x j = fst f x j (3 , tt)
module At-line (l : B →∙ Ω Layer.H) where
  Match = target ≡ l
  module From (p : Match) where
    track3 : (x : typ B) → D3.PathTo (fst (b 3) x) (slot3 l x)
    track3 x = D3.decode {a = fst (b 3) x} {y = slot3 l x} (λ j → slot3 (p j) x)
    track4 : (x : typ B) → D4.PathTo (fst (b 4) x) (slot4 l x)
    track4 x = D4.decode {a = fst (b 4) x} {y = slot4 l x} (λ j → slot4 (p j) x)
    track5 : (x : typ B) → D5.PathTo (fst (b 5) x) (slot5 l x)
    track5 x = D5.decode {a = fst (b 5) x} {y = slot5 l x} (λ j → slot5 (p j) x)
    track6 : (x : typ B) → D6.PathTo (fst (b 6) x) (slot6 l x)
    track6 x = D6.decode {a = fst (b 6) x} {y = slot6 l x} (λ j → slot6 (p j) x)
  module Pair (p q : Match) where
    d3 : typ B → E 50
    d3 x = D3.code (From.track3 p x) (From.track3 q x)
    d4 : typ B → E 51
    d4 x = D4.code (From.track4 p x) (From.track4 q x)
    d5 : typ B → E 52
    d5 x = D5.code (From.track5 p x) (From.track5 q x)
    d6 : typ B → E 58
    d6 x = D6.code (From.track6 p x) (From.track6 q x)
    Pin = ∣ cong Axis.read p ∣₂ ≡ ∣ cong Axis.read q ∣₂
    Test = (v : E 51) → d4 (pt MarkedHighNull.Z , v) ≡ 0ₖ 51
    private
      abstract
        same : cong Axis.read p ≡ cong Axis.read q → Test
        same h v = cong (D4.code (From.track4 p x)) (sym path)
          ∙ D4.same {a = fst (b 4) x} {y = slot4 l x} (From.track4 p x)
          where
          x : typ B
          x = pt MarkedHighNull.Z , v
          path : From.track4 p x ≡ From.track4 q x
          path j = D4.decode {a = fst (b 4) x} {y = slot4 l x} (λ i → fst (h j i) v)
    abstract
      pinned : Pin → T.∥ Test ∥₁
      pinned s = T.map same (Iso.fun ST.PathIdTrunc₀Iso s)
