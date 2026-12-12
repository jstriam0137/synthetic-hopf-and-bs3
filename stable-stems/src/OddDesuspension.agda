{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OddDesuspension where

-- Lift the odd part of the actual projection into π₁₀(S³), uniquely
-- among classes killed by 15. This lift uses the Whitehead correction,
-- before any coordinates on the seventh stable stem are chosen.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq; propBiimpl→Equiv)
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_; isProp¬)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Client using (K; AtOne; necessary; unique; stabilize)
open import StemSeven.Projection using (G; D₇; Projection; SphereFibre)
open import StemSeven.FromThree using (S)
open import StemSeven.FourthStem using (q; chart; fourth-stem; two-cosets)
open import StemSeven.SixKernel using (E; four)
open import StemSeven.SixOdd using (module Low; module Mid; module High; module Six)
open import StemSeven.Parity using (double)
open import StemSeven.SuspensionZero using (first)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.BoundTransfers using (group-equiv-bound; fin-bound)
import StemSeven.SixOdd as Odd
import StemSeven.FifteenPart as Part
import StemSeven.NormalForm as N
import StemSeven.Reduction as R
import StemSeven.Parity as Parity
import StemSeven.PrimaryAssembly as Seven
import OddTargets as Targets

private
  module L = GroupStr (snd S)
  module D = GroupStr (snd D₇)
  module H = GroupStr (snd G)
  module Lower = Odd.Lower q chart fourth-stem
  size = group-equiv-bound Seven.low-15 (fin-bound 15)
  count = two-cosets Seven.james-nonzero
  up = Lower.odd count 7

module On (h : Projection) (s : SphereFibre h) where
  module Q = Targets.On h s
  module C = N.On h s
  private
    module J = Odd.On q chart fourth-stem h s
    module Red = R.On h s

    abstract
      twice : (n : ℕ) → fst double (pos n ℤ[ D₇ ]· C.carry) ≡ pos (n · 2) ℤ[ G ]· Q.P.x
      twice n = homPresℤ· double C.carry (pos n) ∙ cong (pos n ℤ[ G ]·_) C.read-carry
        ∙ sym (multiply G Q.P.x n 2)

      fifteen : fst (Mid.scale 15) (pos 8 ℤ[ D₇ ]· C.carry) ≡ D.1g
      fifteen = sym (multiply D₇ C.carry 15 8) ∙ Parity.On.mono h s _
        (twice 120 ∙ Q.reflect 240 (Q.C.period-240 _))

    low : fst (Low.group 15)
    low = invEq (fst up) (pos 8 ℤ[ D₇ ]· C.carry , fifteen)

  β : fst S
  β = fst low

  abstract
    period : pos 15 ℤ[ S ]· β ≡ L.1g
    period = snd low

    four-suspensions : fst four β ≡ pos 8 ℤ[ D₇ ]· C.carry
    four-suspensions = sym (Lower.computes count 7 low) ∙ cong fst (secEq (fst up) _)

    whitehead : fst first (fst four β) ≡ pos 8 ℤ[ StemSeven.Projection.A ]· Red.c
    whitehead = cong (fst first) four-suspensions ∙ homPresℤ· first C.carry (pos 8)
      ∙ cong (pos 8 ℤ[ StemSeven.Projection.A ]·_) C.correction

    six-suspensions : fst E β ≡ pos 16 ℤ[ G ]· Q.P.x
    six-suspensions = cong (fst double) four-suspensions ∙ twice 8

    unique-lift : (y : fst S) → pos 15 ℤ[ S ]· y ≡ L.1g →
      fst E y ≡ pos 16 ℤ[ G ]· Q.P.x → y ≡ β
    unique-lift y p u = cong fst (isInjective→isMono (Six.restriction 15) (J.injective 7)
      {x = y , p} {y = low} (kerGroup≡ (High.scale 15) (u ∙ sym six-suspensions)))

  private
    killed : (n : ℕ) (u : fst S) → pos 15 ℤ[ S ]· u ≡ L.1g →
      pos 15 ℤ[ S ]· (pos n ℤ[ S ]· u) ≡ L.1g
    killed n u p = homPresℤ· (Low.scale 15) u (pos n) ∙ cong (pos n ℤ[ S ]·_) p ∙ rUnitℤ· S (pos n)

    abstract
      read : (n : ℕ) → fst E (pos n ℤ[ S ]· β) ≡ pos (n · 16) ℤ[ G ]· Q.P.x
      read n = homPresℤ· E β (pos n) ∙ cong (pos n ℤ[ G ]·_) six-suspensions
        ∙ sym (multiply G Q.P.x n 16)

      push : (n : ℕ) → pos n ℤ[ S ]· β ≡ L.1g →
        pos (n · 16) ℤ[ K ]· stabilize h ≡ GroupStr.1g (snd K)
      push n p = Q.preserve (n · 16) (sym (read n) ∙ cong (fst E) p ∙ IsGroupHom.pres1 (snd E))

      pull : (n : ℕ) → pos (n · 16) ℤ[ K ]· stabilize h ≡ GroupStr.1g (snd K) →
        pos n ℤ[ S ]· β ≡ L.1g
      pull n p = cong fst (J.injective 7 (pos n ℤ[ S ]· β , killed n β period)
        (kerGroup≡ (High.scale 15) (read n ∙ Q.reflect (n · 16) p)))

      recover : (m n : ℕ) (u : fst S) → pos 15 ℤ[ S ]· u ≡ L.1g →
        pos (m · 16) ℤ[ G ]· Q.P.x ≡ pos n ℤ[ G ]· fst E u →
        pos m ℤ[ S ]· β ≡ pos n ℤ[ S ]· u
      recover m n u p eq = cong fst
        (isInjective→isMono (Six.restriction 15) (J.injective 7)
          {x = pos m ℤ[ S ]· β , killed m β period} {y = pos n ℤ[ S ]· u , killed n u p}
          (kerGroup≡ (High.scale 15) (read m ∙ eq ∙ sym (homPresℤ· E u (pos n)))))

  -- The indices of the top degrees in the two normalized squares
  -- are already determined by these equalities in π₁₀(S³).
  i₃ = fst Q.Three.index
  i₅ = fst Q.Five.index

  abstract
    moore-coordinate : pos 5 ℤ[ S ]· β ≡ pos i₃ ℤ[ S ]· Seven.α₃
    moore-coordinate = recover 5 i₃ Seven.α₃
      (multiply S Seven.α₃ 5 3 ∙ cong (pos 5 ℤ[ S ]·_) Seven.α₃-period ∙ rUnitℤ· S (pos 5))
      (Q.Three.computes ∙ cong (pos i₃ ℤ[ G ]·_) Q.three-one)

    projective-coordinate : pos 3 ℤ[ S ]· β ≡ pos i₅ ℤ[ S ]· Seven.Five.element
    projective-coordinate = recover 3 i₅ Seven.Five.element
      (multiply S Seven.Five.element 3 5 ∙ cong (pos 3 ℤ[ S ]·_) Seven.Five.period ∙ rUnitℤ· S (pos 3))
      (Q.Five.computes ∙ cong (pos i₅ ℤ[ G ]·_) (Q.C.five-high-one 0))

  Exact15 = (¬ pos 5 ℤ[ S ]· β ≡ L.1g) × (¬ pos 3 ℤ[ S ]· β ≡ L.1g)

  abstract
    criterion : AtOne K (stabilize h) ≃ Exact15
    criterion = propBiimpl→Equiv (unique K _) (isProp× (isProp¬ _) (isProp¬ _))
      (λ a → let p , q' = necessary K _ a in (λ u → p (push 5 u)) , (λ v → q' (push 3 v)))
      (λ { (p , q') → Q.C.original Q.C.binary-bound
        ((λ u → p (pull 5 u)) , (λ v → q' (pull 3 v))) })

  module Generated (test : Exact15) where
    private module B = Part.On.Part (β , period , test) size
    chart15 : GroupEquiv (ℤGroup/ 15) (Low.group 15)
    chart15 = B.chart
    at-one : fst (fst (fst chart15) (1 , tt)) ≡ β
    at-one = B.at-one
