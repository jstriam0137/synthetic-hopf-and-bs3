{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenFifthBracket where

-- A representative of the fifth-sphere bracket is obtained one loop
-- down. Doubling factors through η₁₁, and the Hopf image is detected
-- by reversing the bracket after passing to S⁹.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T

private module FifthInvolutionHopf where
  -- The marked involution on S⁵ cannot desuspend, because π₁₁(S⁴)
  -- is odd. Descent through the James fibre detects it in π₁₂(S⁹).
  open import Cubical.Relation.Nullary.Base using (¬_)
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Connected using (isConnectedSubtr)
  open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import StemSeven.TorsionTransfer using (inverse)
  open import StemSeven.Cyclic120 using (module Chart)
  open import ThreeByThree using (send; Period)
  open import UnstableClient using (eleven-four; fourth-stem)
  open import FifthInvolution using (A; u; order; nonzero)
  open import FiveFibre using (James; Agreement)
  open import FibreCohomology using (down)
  import LoopCancellation
  import LoopHopf
  import FifthJamesHalves
  import BinaryEHPKernel
  open IsGroupHom

  module L = LoopHopf.Between (S₊∙ 4) (S₊∙ 8) using (H)

  private
    E = suspMapπ'Hom {A = S₊∙ 4} 10
    module X = GroupStr (snd A)
    module B = Chart 14 (π'Gr 10 (S₊∙ 4)) eleven-four using (period)
    abstract
      odd : isInIm E u → u ≡ 1π' 12
      odd q = sym (snd (inverse 2 15 1 7 refl) A u order) ∙ X.·IdR _
        ∙ T.rec (X.is-set _ _) (λ { (v , t) → cong (pos 15 ℤ[ A ]·_) (sym t)
            ∙ send {n = 15} E v (B.period v) }) q

      bound : (v : fst (π'Gr 12 (S₊∙ 9))) → Period 1 (π'Gr 12 (S₊∙ 9)) v
      bound v = isContr→isProp (fourth-stem 3) _ _

  module On (h : James) (p : Agreement h) where
    private
      module J = FifthJamesHalves.On h p using (module G; module I₀; high)
      c = isConnectedSubtr 4 3 J.I₀.connected
      module K = LoopCancellation.For J.G.fib c 8
        (λ a t → down a 11 (down a 12 (down a 13 (down a 14
          (down a 15 (down a 16 (down a 17 (down a 18 (down a 19 (down a 20 (J.high a t)))))))))))
      module D = BinaryEHPKernel.At.On (S₊∙ 4) (S₊∙ 8) h J.I₀.j (λ _ → refl) 9 using (module With)
      module Test = D.With K.cancel 0 0 bound using (descend)

    abstract
      live : ¬ isInKer (L.H h 10) u
      live q = nonzero (odd (Test.descend 1 (inverse 1 2 1 1 refl) u q
        T.∣ 1π' 11 , pres1 (snd E) ∙ sym order ∣₁))

private module FifthReverseHopf where
  -- A nonzero involution in π₁₂(S⁹) is the left input. Its dual is
  -- necessarily 4ν₂. Reversal lands in a single nonzero class.

  open import Cubical.Foundations.Pointed
  open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import StemThree.TwoPrimaryReadout using (multiply)
  import HigherStems.Toda as Toda
  import NinthStemCandidate as N
  import EleventhStemCandidate as E

  private module FifthReverseValue where
    -- Reversing the Hopf image gives ⟨8σ₂,2,4ν₂⟩. Sliding the eight
    -- across the middle map identifies the value with 4⟨σ₂,16,ν₂⟩.

    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
    open import StableStems.Range using (module Stem)
    open import HigherStems.ScalarComposition using (degree; source-degree; pinchMultiple-class)
    open import Cubical.Homotopy.Group.Base using (π'Gr)
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
    open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import HigherStems.HopfPrimary using (σ; σ₂; σ₂-class)
    import HigherStems.TodaNullVariation as Variation
    import TodaSlide
    import HigherStems.FourthVanishing as Fourth
    open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
    open import Cubical.Data.Empty using (⊥)
    open import Cubical.Homotopy.Group.Base using (1π')
    open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
    open import Cubical.Algebra.Group.ZAction using (rUnitℤ·)
    open import MuProduct using (μη²)
    import ElevenFactor
    open ElevenFactor.Reverse using (outer; middle)
    open import ElevenOrderEight using (nonzero)
    open import ElevenReversal using (identity)
    import HigherStems.TodaNaturality as Natural
    import EleventhProducts as P
    import TodaCoset
    import TodaTailMultiple

    tail = E.right ∘∙ degree 22 4
    module B = Toda.Bracket outer middle tail using (Classes; Member)
    module Q = TodaCoset.For E.left E.middle tail using (module Read; G; L; R; post; pre)
    module Take = Natural.Pre E.left E.middle E.right (degree 22 4) using (candidate)

    private
      module Factor = TodaTailMultiple.On E.left E.middle E.right 4 using (pre; scale)
      eight = degree 19 8
      module Replace = Variation.SameLeftClass outer (E.left ∘∙ eight) middle tail using (member)
      module Slide = TodaSlide.Left E.left eight middle tail using (middle)
      up = compGroupHom (GroupEquiv→GroupHom (Stem.step 7 2))
        (GroupEquiv→GroupHom (Stem.step 7 3))
      G = Stem.G 7 4
      K = π'Gr 19 (S₊∙ 20)

      abstract
        suspended : fst up ∣ σ₂ 2 ∣₂ ≡ ∣ E.left ∣₂
        suspended = cong (fst up) (σ₂-class 2)
          ∙ homPresℤ· up ∣ σ 2 ∣₂ (pos 225) ∙ sym (σ₂-class 4)

        first : ∣ outer ∣₂ ≡ ∣ E.left ∘∙ eight ∣₂
        first = cong (fst up) (sym (pinchMultiple-class 17 8 (σ₂ 2)))
          ∙ homPresℤ· up ∣ σ₂ 2 ∣₂ (pos 8)
          ∙ cong (pos 8 ℤ[ G ]·_) suspended ∙ sym (source-degree 19 8 E.left)

        sixteen : ∣ eight ∘∙ middle ∣₂ ≡ ∣ E.middle ∣₂
        sixteen = source-degree 19 2 eight
          ∙ cong (pos 2 ℤ[ K ]·_) (sym (pinchMultiple-class 19 8 (idfun∙ _)))
          ∙ sym (multiply K ∣ idfun∙ _ ∣₂ 2 8)
          ∙ pinchMultiple-class 19 16 (idfun∙ _)

        twice : (a : fst Q.L) → pos 2 ℤ[ Q.G ]· fst P.pre a ≡ 1π' 24
        twice a = choose (P.alternatives a)
          where
          choose : (fst P.pre a ≡ 1π' 24) ⊎ (fst P.pre a ≡ P.product) →
            pos 2 ℤ[ Q.G ]· fst P.pre a ≡ 1π' 24
          choose (inl p) = cong (pos 2 ℤ[ Q.G ]·_) p ∙ rUnitℤ· Q.G (pos 2)
          choose (inr p) = cong (pos 2 ℤ[ Q.G ]·_) p ∙ P.twice

        left-zero : (a : fst Q.L) → fst Q.pre a ≡ 1π' 24
        left-zero a = Factor.pre a ∙ multiply Q.G (fst P.pre a) 2 2
          ∙ cong (pos 2 ℤ[ Q.G ]·_) (twice a) ∙ rUnitℤ· Q.G (pos 2)

        right-zero : (b : fst Q.R) → fst Q.post b ≡ 1π' 24
        right-zero b = cong (fst Q.post) (Fourth.all-zero b) ∙ IsGroupHom.pres1 (snd Q.post)

      module Test = Q.Read {W = Q.G} idGroupHom left-zero right-zero using (independent)

      abstract
        compare : (c : E.Candidate) (x : B.Classes) → B.Member x → x ≡ μη²
        compare c x m = Test.independent
          (x , Slide.middle E.middle sixteen x (Replace.member first x m))
          (Take.candidate c) ∙ Factor.scale (fst c) ∙ identity c

    abstract
      value : (x : B.Classes) → B.Member x → x ≡ μη²
      value x m = T.rec (GroupStr.is-set (snd Q.G) x μη²) (λ c → compare c x m) E.exists

      excludes : B.Member (1π' 24) → ⊥
      excludes m = nonzero (sym (value (1π' 24) m))

  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
  open import Cubical.Data.Sum.Base using (_⊎_)
  open import Cubical.Relation.Nullary.Base using (¬_)
  open import Cubical.Data.Empty using (isProp⊥)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
  open import StableStems.Third using (third-stem)
  open import HigherStems.ScalarComposition using (degree; source-degree)
  open import HigherStems.ExistingHopfOrders using (third-period; seventh-period)
  open import HigherStems.HopfPrimary using (ν₂; module WithPeriods)
  open import ThreeByThree using (Period)
  import TodaReversal
  import SphereDual
  import HigherStems.EtaCube as Cube
  import SevenSplit
  open import ElevenFactor using (module Reverse)
  open import ElevenReversal using (W; module Dual; middle; top; degree-square; sigma-square; sigma-test)
  open FifthReverseValue using (tail; module B; excludes)

  private
    module Periods = WithPeriods third-period seventh-period using (eight-ν₂)
    K = π'Gr 22 (S₊∙ 20)
    module Half = SevenSplit.Half 23 12 refl K (third-stem 15) using (unique)
    e = suspMapπ'Hom {A = S₊∙ 19} 21

    abstract
      two : Period 2 K ∣ tail ∣₂
      two = cong (pos 2 ℤ[ K ]·_) (source-degree 22 4 E.right)
        ∙ sym (multiply K ∣ E.right ∣₂ 2 4)
        ∙ sym (homPresℤ· e ∣ ν₂ 14 ∣₂ (pos 8))
        ∙ cong (fst e) (Periods.eight-ν₂ 14) ∙ IsGroupHom.pres1 (snd e)

      live : ¬ ∣ tail ∣₂ ≡ 1π' 23
      live p = Cube.nonzero-suspended 15 (cong (fst e) (Cube.stable-four 14)
        ∙ homPresℤ· e ∣ ν₂ 14 ∣₂ (pos 4) ∙ sym (source-degree 22 4 E.right) ∙ p)

      values : (a : S₊∙ 23 →∙ S₊∙ 20) → ∣ a ∘∙ degree 22 2 ∣₂ ≡ 1π' 23 →
        (∣ a ∣₂ ≡ 1π' 23) ⊎ (∣ a ∣₂ ≡ ∣ tail ∣₂)
      values a p = Half.unique ∣ tail ∣₂ two live ∣ a ∣₂ (sym (source-degree 22 2 a) ∙ p)

    bottom : S₊∙ 23 →∙ Dual.Maps (S₊∙ 9)
    bottom = SphereDual.Sphere.chart 22 9
    module Pair = SphereDual.Pairing W using (module Detect; module Zero)
    module First = SphereDual.Mark 22 2 middle tail
      (SphereDual.maps-connected 19 10 23 (15 , refl)) values
    module Detect = Pair.Detect {A = S₊∙ 12} bottom (SphereDual.Sphere.chart 8 23)
      (Dual.homogeneous (S₊∙ 22))
      (SphereDual.maps-connected 22 7 23 (21 , refl))
      (SphereDual.maps-connected 8 21 12 (4 , refl))

  module At (f : S₊∙ 12 →∙ S₊∙ 9) (p : Period 2 (π'Gr 11 (S₊∙ 9)) ∣ f ∣₂)
            (nz : ¬ (∣ f ∣₂ ≡ 1π' 12)) where
    module A = Toda.Bracket f N.middle N.right using (Member)
    private
      module Triple = TodaReversal.For f N.middle N.right W using (module Standard)
      module Standard = Triple.Standard (Dual.homogeneous (S₊∙ 11)) (Dual.homogeneous (S₊∙ 18))
        using (module Test)
      module Test = Standard.Test bottom using (module Out; module Realization; image)
      module Realize = Test.Realization Reverse.outer Reverse.middle tail middle middle top
        using (evaluate; reverse)

      abstract
        first : ∣ Dual.pre f ∘∙ bottom ∣₂ ≡ ∣ middle ∘∙ tail ∣₂
        first = First.identify (Dual.pre f ∘∙ bottom)
          (SphereDual.period 10 22 2 f bottom (source-degree 11 2 f ∙ p))
          (Detect.nonzero (Dual.homogeneous (S₊∙ 11)) f nz)

        faithful : (y z : B.Classes) → Realize.evaluate y ≡ Realize.evaluate z → y ≡ z
        faithful y z q = SphereDual.faithful (top ∘∙_)
          (SphereDual.maps-connected 12 17 24 (0 , refl)) y z
          (Test.Out.faithful (ST.map (top ∘∙_) y) (ST.map (top ∘∙_) z) q)

        zero : Test.image (1π' 20) ≡ Realize.evaluate (1π' 24)
        zero = cong ∣_∣₂ (→∙Homogeneous≡ (Dual.homogeneous (S₊∙ 19))
          (funExt λ x → snd (post∘∙ (S₊∙ 20) (fst bottom x)))) ∙ sym
          (cong Test.Out.classes (cong ∣_∣₂ (snd (post∘∙ (S₊∙ 24) top)))
            ∙ cong ∣_∣₂ (Pair.Zero.exchange-zero (S₊∙ 23) (S₊∙ 19)))

    abstract
      excludes-zero : ¬ A.Member (1π' 20)
      excludes-zero m = T.rec isProp⊥ (λ { (y , r , e) →
        excludes (subst B.Member (faithful y (1π' 24) (sym e ∙ zero)) r) })
        (Realize.reverse first degree-square (sigma-square sigma-test)
          (SphereDual.lifts 19 10 23 (15 , refl))
          (SphereDual.lifts 12 17 20 (4 , refl)) (1π' 20) m)

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary.Base using (¬_)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣ)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import HigherStems.ScalarComposition using (degree; source-degree)
open import ThreeByThree using (send; Period)
open import FiveFibre using (James; Agreement)
open import FifthInvolution using (A; u; order; Rep)
open import FifteenFifthInclusion using (A₅; A₉; H; module L)
import NinthStemCandidate as N
import HigherStems.Toda as Toda
import HigherStems.TodaNaturality as Natural
import TodaRaise

import FifthBracketInput

import MooreBracketPeriod
open S using (∣_∣₂)

module Symbol (v : Rep) = Toda.Bracket (fst v) N.middle N.right
Mark : fst A₅ → Type₀
Mark y = Σ[ v ∈ Rep ] Symbol.Member v y

private
  U = π'Gr 10 (Ω (S₊∙ 5))
  W = π'Gr 18 (Ω (S₊∙ 5))
  D = π'Gr 11 (S₊∙ 9)
  d = degree 10 2
  down = L.Source.down 10
  up = L.Source.up 18
  module X = GroupStr (snd A₅)
  module Y = GroupStr (snd A₉) using (inv)

  abstract
    reps : (x : fst U) → T.∥ Σ[ f ∈ (S₊∙ 11 →∙ Ω (S₊∙ 5)) ] ∣ f ∣₂ ≡ x ∥₁
    reps = S.elim (λ _ → isProp→isSet T.squash₁) λ f → T.∣ f , refl ∣₁

  module At (f : S₊∙ 11 →∙ Ω (S₊∙ 5)) (q : ∣ f ∣₂ ≡ fst down u) where
    module B = Toda.Bracket f d N.right-base using (Candidate; Member; from-null-classes)
    module R = MooreBracketPeriod.On (S₊∙ 5) f N.right-base using (period)
    module Raise = TodaRaise.Loops (S₊∙ 4) 2 f N.right-base using (send)
    v : Rep
    v = botᵣ {A = S₊∙ 4} 11 f , cong (fst (L.Source.up 10)) q ∙ Iso.sec (fst (L.Source.adj 10)) u

    abstract
      exists : T.∥ B.Candidate ∥₁
      exists = B.from-null-classes (source-degree 10 2 f ∙ cong (pos 2 ℤ[ U ]·_) q
        ∙ send {n = 2} down u order) FifthBracketInput.right

      two : (x : fst W) → B.Member x → Period 2 A₅ (fst up x)
      two x m = send {n = 2} up x (R.period FifthBracketInput.test x m)

      mark : (x : fst W) → B.Member x → Mark (fst up x)
      mark x m = v , subst (Symbol.Member v) (sym (GroupTheory.invUniqueL A₅
          {g = fst up x} {h = fst up x} (cong (fst up x X.·_) (sym (X.·IdR _)) ∙ two x m)))
        (Raise.send x m)

    module Read (h : James) (p : Agreement h) where
      post = π'∘∙Hom 10 h
      g = botᵣ {A = S₊∙ 8} 11 (h ∘∙ f)
      module Push = Natural.Post h f d N.right-base using (class-map; member)
      module RaisePost = TodaRaise.Loops (S₊∙ 8) 2 (h ∘∙ f) N.right-base using (send)
      abstract
        image : ∣ g ∣₂ ≡ fst (L.H h 10) u
        image = cong (fst (L.Target.up 10)) (cong (fst post) q)

        period : Period 2 D ∣ g ∣₂
        period = cong (pos 2 ℤ[ D ]·_) image ∙ send {n = 2} (L.H h 10) u order

      module Test = FifthReverseHopf.At g period (λ r → FifthInvolutionHopf.On.live h p (sym image ∙ r))
        using (module A; excludes-zero)

      abstract
        live : (x : fst W) → B.Member x → ¬ isInKer (H h) (fst up x)
        live x m r = Test.excludes-zero (subst Test.A.Member (cong Y.inv equal ∙ GroupTheory.inv1g A₉)
          (RaisePost.send (Push.class-map x) (Push.member x m)))
          where
          equal : fst (L.Target.up 18) (Push.class-map x) ≡ 1π' 20
          equal = cong (fst (L.Target.up 18)) (cong (fst (π'∘∙Hom 18 h))
            (sym (Iso.ret (fst (L.Source.adj 18)) x))) ∙ r

Witness : Type₀
Witness = Σ[ y ∈ fst A₅ ] Period 2 A₅ y × Mark y ×
  ((h : James) → Agreement h → ¬ isInKer (H h) y)

lifted : (f : S₊∙ 11 →∙ Ω (S₊∙ 5)) → ∣ f ∣₂ ≡ fst down u →
  (x : fst W) → Toda.Bracket.Member f d N.right-base x → Witness
lifted f q x m = fst up x , At.two f q x m , At.mark f q x m ,
  λ h p → At.Read.live f q h p x m

abstract
  exists : T.∥ Witness ∥₁
  exists = T.rec T.squash₁ (λ { (f , q) → T.map
    (λ { (x , m) → lifted f q x m }) (At.exists f q) }) (reps (fst down u))
