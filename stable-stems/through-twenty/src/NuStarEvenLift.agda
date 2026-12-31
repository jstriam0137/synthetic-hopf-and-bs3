{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NuStarEvenLift where

-- A desuspension of the opposite bracket. Its H₁₆ reading vanishes
-- and its binary stable image, together with the η-product, gives
-- coordinates on the first two stable factors.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.Group.Morphisms

private module NuStarReverseChoice where
  -- The reversed diagram supplies a class which already starts on S¹⁵.
  -- Its stable double is read by the same test as an ordinary ν*.

  import Cubical.HITs.SetTruncation as ST

  private module NuStarReverseValue where
    -- The two-cell square track on S¹⁸ specifies the right face of
    -- ⟨ν₁₅, σ₁₈, −2σ₂₅⟩.  The left face makes no difference to the
    -- scaled image on S¹⁶, so no choice of nullhomotopy is required.
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Sigma using (ΣPathP; _×_)
    open import Cubical.HITs.Susp.Base using (north; south; merid)
    open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; -Π; ∙Π; ∙Π∘∙; 1Π; 1π')
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
    open import SuspensionComposition using (raise)
    open import DoubledCone using (module LevelAt)
    open import StablePrecomposition using (module StableRight)
    open import NuStarReverseAction using (X; Y; Z; U; module At; up; twice)
    import EighteenSquareTrack
    import TodaFixedRight
    import HigherStems.Toda as Br
    import TodaLifting
    open ST using (∣_∣₂)
    open IsGroupHom

    neg = -Π (LevelAt.two 23)
    private
      module B = GroupStr (snd Z)
      module C = GroupStr (snd (π'Gr 31 (S₊∙ 25)))
      e = ∣ idfun∙ (S₊∙ 25) ∣₂
      abstract
        change : (u : S₊∙ 32 →∙ S₊∙ 25) → ∣ neg ∘∙ u ∣₂ ≡ ∣ -Π (∙Π u u) ∣₂
        change u = presinv (snd pre) ∣ LevelAt.two 23 ∣₂
          ∙ cong C.inv (pres· (snd pre) e e
            ∙ cong₂ C._·_ (cong ∣_∣₂ (∘∙-idʳ u)) (cong ∣_∣₂ (∘∙-idʳ u)))
          where
          pre : GroupHom (π'Gr 24 (S₊∙ 25)) (π'Gr 31 (S₊∙ 25))
          pre = StableRight.precompose 7 16 u (S₊∙ 25)

        distribute : (a : S₊∙ 25 →∙ S₊∙ 18) (b : S₊∙ 32 →∙ S₊∙ 25) →
          a ∘∙ -Π b ≡ -Π (a ∘∙ b)
        distribute a b = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , refl)

        null-neg : -Π (1Π {A = S₊∙ 18} {n = 32}) ≡ 1Π
        null-neg = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , refl)

    module For (σ : S₊∙ 15 →∙ S₊∙ 8) (ν : S₊∙ 18 →∙ S₊∙ 15)
        (down : isSurjective up) (clear : GroupHom Z Z) where
      open At σ down clear
      g = raise 14 7 10 σ
      module R = TodaLifting.Right ν g neg s using (module Target; member)
      module M = TodaFixedRight.At ν g last using (module A; difference)

      private
        module Square = EighteenSquareTrack.At σ using (twice)
        abstract
          right : M.A.RightNull
          right = distribute g (∙Π s s)
            ∙ cong -Π (∙Π∘∙ 31 s s g ∙ Square.twice g s refl refl)
            ∙ null-neg

          include : (x : fst X) → M.A.Member x → R.Target.Member x
          include x m = T.rec T.squash₁ (λ p → R.member x
            (subst (λ z → Br.Bracket.Member ν g z x) p m))
            (Iso.fun ST.PathIdTrunc₀Iso (sym (change s)))

      module With (kill : (u : fst Y) → isInKer clear (twice Z (fst post u)))
          (null : ∣ ν ∘∙ g ∣₂ ≡ 1π' 25) where
        private
          module K = Given kill using (kill)
          left : T.∥ M.A.LeftNull ∥₁
          left = Iso.fun ST.PathIdTrunc₀Iso null
          image : M.A.LeftNull → fst Z
          image p = fst test (M.A.value (p , right))
          abstract
            same : (p q : M.A.LeftNull) → image p ≡ image q
            same p q = let w , eq = M.difference p q right in
              sym (B.·IdL _) ∙ cong (B._· image p) (sym (K.kill w))
                ∙ sym (pres· (snd test) (fst before w) (M.A.value (p , right)))
                ∙ cong (fst test) eq

        selected : fst Z
        selected = T.rec→Set B.is-set image same left

        abstract
          represents : T.∥ Σ[ x ∈ fst X ] R.Target.Member x × (fst test x ≡ selected) ∥₁
          represents = T.map (λ p → M.A.value (p , right) , include _ T.∣ (p , right) , refl ∣₁ ,
            cong (T.rec→Set B.is-set image same) (T.squash₁ T.∣ p ∣₁ left)) left

  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π'; ∙Π)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import SuspensionComposition using (S; raise; iterate)
  open import HopfLiftDesuspension using (suspend-composite-at)
  import IndexedSuspensions as I
  import NuStarMirrorRead as Read
  import NuStarReverseAction as Action

  import NuStarMirrorSuspension as Lift
  open IsGroupHom
  open ST using (∣_∣₂)

  Z₁₇ = π'Gr 34 (S₊∙ 17)
  E₁₆ = suspMapπ'Hom {A = S₊∙ 16} 33

  module At (σ : S 14 →∙ S 7) (ν : S 6 →∙ S 3) where
    module A = Read.For σ ν
    open A.A using (f; g; s; module M; module High)
    private
      module X = GroupStr (snd (π'Gr 33 (S 19)))
      e = suspMapπ'Hom {A = S 14} 24
      abstract
        left : ((x : π' 34 (S 19)) → (x X.· x) ≡ X.1g) →
          ∣ raise 15 8 11 M.a ∘∙ ∙Π (raise 16 9 17 M.b) (raise 16 9 17 M.b) ∣₂ ≡ 1π' 34
        left twice = pres· (snd (π'∘∙Hom 33 (raise 15 8 11 M.a))) ∣ raise 16 9 17 M.b ∣₂ ∣ raise 16 9 17 M.b ∣₂
          ∙ twice ∣ raise 15 8 11 M.a ∘∙ raise 16 9 17 M.b ∣₂

        right : ∣ f ∘∙ g ∣₂ ≡ 1π' 25 →
          ∣ raise 7 4 11 M.c ∘∙ raise 16 9 9 M.b ∣₂ ≡ 1π' 26
        right q = cong ∣_∣₂ (cong₂ _∘∙_
            (sym (I.Maps.unpack 18 15 (raise 6 3 12 ν) (raise 7 4 11 M.c) (I.combine 6 3 1 11 ν)))
            (sym (I.Maps.unpack 25 18 (raise 14 7 11 σ) (raise 16 9 9 M.b) (I.combine 14 7 2 9 σ)))
            ∙ sym (suspend-composite-at 17 24 f g)) ∙ cong (fst e) q ∙ pres1 (snd e)

    module For (down : isSurjective Action.up) (clear : GroupHom Action.Z Action.Z)
        (kill : (u : fst Action.Y) → isInKer clear (Action.twice Action.Z (fst (Action.At.post σ down clear) u)))
        (null : ∣ f ∘∙ g ∣₂ ≡ 1π' 25)
        (scale : GroupHom Z₁₇ Z₁₇)
        (natural : (x : fst Action.Z) → fst scale (fst E₁₆ x) ≡ fst E₁₆ (fst clear x)) where
      module V = NuStarReverseValue.For σ f down clear
      module W = V.With kill null using (represents; selected)
      precursor : fst Action.Z
      precursor = W.selected

      selected : fst Z₁₇
      selected = fst E₁₆ precursor

      module Given {G : Group₀} (d : GroupHom Lift.Z G)
          (before : (k : S 63 →∙ S 56) (u : π' 57 (S 45)) → isInKer d (ST.map (_∘∙ k) u))
          (after : (u : π' 61 (S 45)) → isInKer (π'∘∙Hom 60 (raise 6 3 39 ν)) u)
          (twice : (x : π' 34 (S 19)) → (x X.· x) ≡ X.1g) where
        private module Test = A.With d before after using (compare)

        Witness = Σ[ x ∈ fst Lift.X ] (fst scale (fst Read.initial x) ≡ selected) ×
          (Σ[ z ∈ fst Lift.Z ] High.Triple.InBracket z × (fst d z ≡ fst d (fst Read.rise x)))

        abstract
          represents : T.∥ Witness ∥₁
          represents = T.map2 (λ { t (x , m , q) → x , natural (fst (iterate 32 14 1) x) ∙ cong (fst E₁₆) q , Test.compare t x m })
            (M.compare (left twice) (right null)) W.represents

open import Cubical.Data.Sigma using (_×_)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.HLevels using (isProp×; isPropΠ)
open import Cubical.Data.Int.Base using (pos)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (1π'; π'Gr; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import DyadicPowers using (module Op)
open import CyclicDyadicPair using (Independent)
open import DyadicPowers using (dyadic; natural)
open import StableTower using (exists₁₂)
open import StableStems.Range using (module Stem)
open import SuspensionComposition using (S; iterate; module Post)
open import SuspensionThrough using (split)
open import LowProducts using (ν)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import NuStarPrimary using (A; module P)
open import NuStarStable using (G₁₈; InBracket)
open import NuStarStageReading using (sigma; nu)
open import NuStarUnstableDetection using (project; c)
open import EighteenUpperColumns using (A₁₆; A₁₇; from-seventeen; E₁₆)
import HopfWitnesses as W
import EighteenUpperParity as Parity
import EighteenRimDouble as Rim
import EighteenTail
import EighteenProductBound
import IndexedSuspensions as I
import ElevenStability
import NuStarReverseAction as Action
import NuStarMirrorRead as Read
import NuStarMirrorSuspension as Lift
import NuStarPrecursorPeriod as Order
import EighteenBinary as B
import EighteenEtaReading as Eta
import DoubledSigmaEvery
import NuStarEight
import FourteenStable
import FifteenNuProducts
import NullHopf
import MarkedNullHopf
open IsGroupHom

parity = compGroupHom from-seventeen Parity.parity

private
  module A₀ = GroupStr (snd A)
  module U = NuStarReverseChoice.At W.σ W.ν using (module A; module For)
  module X = GroupStr (snd (π'Gr 33 (S 19)))
  module D = EighteenProductBound.In P.binary EighteenTail.sep using (d; products)
  top = Stem.stabilize 11 3
  low = Torsion.scale A₁₆ (π'-comm 32 {A = S₊∙ 16}) 63
  clear = Torsion.scale A₁₇ c 63
  double = Torsion.scale A B.comm 63
  independent : (x : fst A) → isProp (Independent A 2 0 x Eta.axis)
  independent x = isProp× (Op.is-set A _ _) (isProp× (Op.is-set A _ _)
    (isProp× (isPropΠ λ _ → Empty.isProp⊥)
      (isProp× (isPropΠ λ _ → Empty.isProp⊥) (isPropΠ λ _ → Empty.isProp⊥))))

  abstract
    down : isSurjective Action.up
    down x = T.map (λ { (v , q) → fst (iterate 15 4 2) v ,
      I.Classes.unpack 26 15 (fst Action.up (fst (iterate 15 4 2) v))
        (fst (fst top) (fst ElevenStability.stabilize v))
        (sym (split 15 4 2 9 v) ∙ split 15 4 8 3 v
          ∙ sym (I.through 11 0 3 (fst ElevenStability.stabilize v)))
        ∙ cong (fst (fst top)) q ∙ secEq (fst top) x })
      (ElevenStability.onto (invEq (fst top) x))

    null : ∣ U.A.A.f ∘∙ U.A.A.g ∣₂ ≡ 1π' 25
    null = cong ∣_∣₂ (sym (cong₂ _∘∙_ (nu 10) (sigma 9)))
      ∙ sym (Post.natural 21 14 11 (ν 7) 3 ∣ σ 6 ∣₂)
      ∙ cong (fst (iterate 21 11 3)) (NullHopf.other-order MarkedNullHopf.full)
      ∙ pres1 (snd (iterate 21 11 3))

    twice : (x : fst (π'Gr 33 (S 19))) → (x X.· x) ≡ X.1g
    twice x = cong (x X.·_) (sym (X.·IdR x)) ∙ FourteenStable.Sphere.twice 4 x

    stable : (v : fst G₁₈) → InBracket v → Independent A 2 0 (fst P.binary v) Eta.axis
    stable v m = T.rec (independent _) (λ t →
      T.rec (independent _) (λ { (w , live , d) →
        subst (Independent A 2 0 (fst P.binary v)) (cong (fst P.binary) d)
          (B.Over.pair t (fst P.binary v)
            (T.map (λ { (u , nz , e) → u , nz , cong (fst P.binary) e })
              (DoubledSigmaEvery.Nu.detect t v m)) ∣ w ∣₂ live) })
        (Eta.Over.marked t)) exists₁₂

    odd-factor : (x : fst A₁₇) → dyadic A 2 (fst project (fst clear x)) ≡ dyadic A 2 (fst project x)
    odd-factor x = cong (dyadic A 2) (homPresℤ· project x (pos 63))
      ∙ sym (natural double 2 (fst project x)) ∙ sym (A₀.·IdR _)
      ∙ snd (inverse 2 63 1 31 refl) A y (cong (y A₀.·_) (A₀.·IdR y) ∙ NuStarEight.exponent (fst project x))
      where
      y : fst A
      y = dyadic A 2 (fst project x)

    move : (x y : fst A) → dyadic A 2 x ≡ dyadic A 2 y →
      Independent A 2 0 x Eta.axis → Independent A 2 0 y Eta.axis
    move x y e (a , b , p , q , r) = NuStarEight.exponent y , b ,
      (λ h → p (e ∙ h)) , q , λ h → r (e ∙ h)

    even-start : (x : fst Lift.X) → isInKer parity (fst Read.initial x)
    even-start x = Parity.Parity.triangle (fst Rim.E₁₅ x)
      ∙ cong (fst Parity.P.parity) (Rim.J.suspends x) ∙ pres1 (snd Parity.P.parity)

  module T₀ = U.For down low Order.sigma null clear
    (λ x → sym (homPresℤ· E₁₆ x (pos 63))) using (module Given; module W; precursor; selected)
  module Test = T₀.Given D.d D.products FifteenNuProducts.Maps.nu-by twice using (represents)

precursor : fst A₁₆
precursor = T₀.precursor

selected : fst A₁₇
selected = T₀.selected

abstract
  even : isInKer parity selected
  even = T.rec (Parity.L.V.is-set _ _) (λ { (x , q , _) →
    cong (fst parity) (sym q) ∙ homPresℤ· parity (fst Read.initial x) (pos 63)
      ∙ cong (pos 63 ℤ[ Parity.L.L.group ]·_) (even-start x)
      ∙ rUnitℤ· Parity.L.L.group (pos 63) }) Test.represents

  pair : Independent A 2 0 (fst project selected) Eta.axis
  pair = T.rec (independent _) (λ { (x , q , z , m , t) → move (fst P.binary z) (fst project selected)
    (cong (Op.twice A) (sym (natural P.binary 1 z) ∙ t ∙ natural P.binary 1 (fst Read.rise x))
      ∙ sym (odd-factor (fst Read.initial x)) ∙ cong (λ u → dyadic A 2 (fst project u)) q)
    (stable z m) }) Test.represents

  -- Keep the underlying bracket member for lower desuspensions.
  reverse : T.∥ Σ[ x ∈ fst Lift.X ] Lift.For.Low.Member W.σ W.ν x ×
    (fst clear (fst Read.initial x) ≡ selected) ∥₁
  reverse = T.map (λ { (x , m , q) → x , m ,
    sym (homPresℤ· E₁₆ (fst (iterate 32 14 1) x) (pos 63)) ∙ cong (fst E₁₆) q })
    T₀.W.represents
