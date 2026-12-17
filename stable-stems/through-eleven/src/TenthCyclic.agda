{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenthCyclic where

-- The kernels of stabilization at seven and nine are both cyclic
-- of order eight. The double suspension has image of index two
-- on these kernels, and its own kernel has order two.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundTransfers using (group-extension; finite-cover-bound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import CyclicStabilization using (module Composite; module Cyclic)
open import CyclicKernel using (module TwoCosets)
open import TenthSuspensions using (A; E₉; E₁₀; E₁₁; from-nine; from-ten; module Eleven)
open import TenthKernels using (module K₈; module K₉; module K₁₀; mark-eight)
open import OctonionicSquare using (module Tenth)
open Tenth using (module X; double)
open import NullHopf using (s₉; s₁₀; s₁₁)
open import OddTenth using (stable)
open import TenthDetection using (module Whitehead; twelve; obstruction)
import NineSquareEta as N
import NullHopf as H
import MarkedNullHopf as M
import TenthStem

private
  module C₁₀ = Composite E₁₀ E₁₁
  module C₉ = Composite E₉ from-ten
  module C₇ = Composite double from-nine

  abstract
    binary : {G B : Group₀} (f : GroupHom G B) (x : fst G) (z : isInKer f x) →
      ((y : fst G) → isInKer f y → T.∥ Σ[ i ∈ Fin 2 ] pos (fst i) ℤ[ G ]· x ≡ y ∥₁) →
      Bound 2 (Ker f)
    binary {G} {B} f x z k = finite-cover-bound (λ (i : Fin 2) → (pos (fst i) ℤ[ G ]· x) ,
      homPresℤ· f x (pos (fst i)) ∙ cong (pos (fst i) ℤ[ B ]·_) z ∙ rUnitℤ· B (pos (fst i)))
      (λ a → T.map (λ { (i , p) → i , kerGroup≡ f p }) (k (fst a) (snd a)))

    on-nine : Bound 2 (Ker E₉)
    on-nine = binary E₉ K₉.u (K₉.killed K₉.C.generator) (λ x → transport (K₉.kernel x))

    on-ten : Bound 2 (Ker E₁₀)
    on-ten = binary E₁₀ K₁₀.u (K₁₀.killed K₁₀.C.generator) (λ x → transport (K₁₀.kernel x))

    on-eleven : Bound 2 (Ker E₁₁)
    on-eleven l u = T.map (λ { (c , p) → c , λ i j r → kerGroup≡ E₁₁ (p i j r) })
      (StemThree.BoundTransfers.image-two-candidates (λ (x : Ker E₁₁) → fst x) (1π' 21) Eleven.square
        (λ x → T.∣ Eleven.kernel (fst x) (snd x) ∣₁) l u)

    on-double : Bound 2 (Ker double)
    on-double l u = T.map (λ { (c , p) → c , λ i j r → kerGroup≡ double (p i j r) })
      (StemThree.BoundTransfers.image-two-candidates (λ (x : Ker double) → fst x) (1π' 17) N.obstruction
        (λ x → transport (N.kernel (fst x)) (snd x)) l u)

    dies : isInKer from-nine s₉
    dies = H.stable ∙ M.full

  module Cosets = TwoCosets C₇.restrict (s₉ , dies)

  abstract
    outside : ¬ isInIm C₇.restrict (s₉ , dies)
    outside p = N.outside (T.map (λ { (x , q) → fst x , cong fst q }) p)

    ten : Bound 4 (Ker from-ten)
    ten = C₁₀.bound on-eleven on-ten

    nine : Bound 8 (Ker from-nine)
    nine = C₉.bound ten on-nine

    seven : Bound 8 (Ker stable)
    seven = group-extension C₇.restrict (Cosets.cancel outside 4 nine) (C₇.fibre on-double)

    bottom-dies : isInKer stable X.bottom
    bottom-dies = cong (fst from-nine) (sym N.carry) ∙ homPresℤ· from-nine s₉ (pos 2)
      ∙ cong (pos 2 ℤ[ A 12 ]·_) dies ∙ rUnitℤ· (A 12) (pos 2)

    bottom-period : pos 24 ℤ[ A 7 ]· X.bottom ≡ 1π' 17
    bottom-period = snd (X.necessary 24 (cong (pos 24 ℤ[ A 8 ]·_) (sym mark-eight) ∙ K₈.period))

    twelve-ten : pos 12 ℤ[ A 10 ]· s₁₀ ≡ 1π' 20
    twelve-ten = sym (homPresℤ· E₉ s₉ (pos 12)) ∙ M.Whitehead.first

    six-eleven : pos 6 ℤ[ A 11 ]· s₁₁ ≡ 1π' 21
    six-eleven = sym (homPresℤ· E₁₀ s₁₀ (pos 6)) ∙ M.Whitehead.middle

    killed : {G B : Group₀} (f : GroupHom G B) (x : fst G) → isInKer f x →
      isInKer f (pos 3 ℤ[ G ]· x)
    killed {G} {B} f x p = homPresℤ· f x (pos 3) ∙ cong (pos 3 ℤ[ B ]·_) p ∙ rUnitℤ· B (pos 3)

module Seven = Cyclic (π'-comm 15 {A = S₊∙ 7}) stable 7 (pos 3 ℤ[ A 7 ]· X.bottom)
  (sym (multiply (A 7) X.bottom 8 3) ∙ bottom-period)
  (killed stable X.bottom bottom-dies) seven (4 , tt) tt
  (λ p → obstruction (multiply (A 7) X.bottom 4 3 ∙ p))

module Nine = Cyclic (π'-comm 17 {A = S₊∙ 9}) from-nine 7 (pos 3 ℤ[ A 9 ]· s₉)
  (sym (multiply (A 9) s₉ 8 3) ∙ TenthStem.Proved.period s₉)
  (killed from-nine s₉ dies) nine (4 , tt) tt (λ p → twelve (multiply (A 9) s₉ 4 3 ∙ p))

module Ten = Cyclic (π'-comm 18 {A = S₊∙ 10}) from-ten 3 (pos 3 ℤ[ A 10 ]· s₁₀)
  (sym (multiply (A 10) s₁₀ 4 3) ∙ twelve-ten)
  (killed from-ten s₁₀ dies) ten (2 , tt) tt
  (λ p → Whitehead.survives (multiply (A 10) s₁₀ 2 3 ∙ p))

module Last = Cyclic (π'-comm 19 {A = S₊∙ 11}) E₁₁ 1 (pos 3 ℤ[ A 11 ]· s₁₁)
  (sym (multiply (A 11) s₁₁ 2 3) ∙ six-eleven)
  M.Whitehead.last on-eleven (1 , tt) tt
  (λ p → Eleven.nonzero (sym Whitehead.eleven ∙ sym (GroupStr.·IdR (snd (A 11)) _) ∙ p))
