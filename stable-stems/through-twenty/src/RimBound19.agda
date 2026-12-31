{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimBound19 where

-- A power of two suffices integrally in π₁₉ of the rim fibre.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T

private module RimAxisPeriods19 where
  -- The two axes and their mixed term have power-of-two order in degree 19.
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Foundations.Equiv using (invEq; secEq; _≃_)
  open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; GroupHom)
  open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
  open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
  open import Cubical.HITs.Susp using (north)
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom; π'-comm)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemSeven.TorsionTransfer using (module Torsion)
  open import StemSeven.CircleExponents using (Exponent)
  open import CellObstruction using (pointed)
  open import DesuspendPowers using (down)
  open import RimSpheres using (Bounds)
  open import StableStems.Range using (module Stem)
  open import StemSeven.JamesReading using (module M)
  import StemSeven.EtaPre as Pre
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import ThreeByThree using (send; Period)
  open import RimAxisSquare using (F; module Pair; module At)
  import Cubical.Homotopy.Connected as Con
  import SuspendedClasses as SC
  open import Cubical.Data.Nat using (ℕ; suc)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ')
  open import RimArmKernel using (W; L; R; Top; attach; module Nineteen)
  import StemSeven.JamesStage as Stage
  import CofibrePowers as B
  import HopfKernel.AttachmentKernel
  import Cubical.Homotopy.Connected
  open import Cubical.Data.Unit using (tt)
  open IsGroupHom

  private
    module A = Stage.At 8
    module J = A.InDegree 18
    G = π'Gr 18 F
    conn : Con.isConnected 3 (typ F)
    conn = Con.isConnectedFun→isConnected 3 (Con.isConnectedFunCancel (fst M.rim) (λ _ → Cubical.Data.Unit.tt) 2
      (Con.isConnectedFunSubtr 2 8 _ M.rim-connected)
      (Con.isConnected→isConnectedFun 3 (Con.isConnectedSubtr 3 5 (sphereConnected 7))))

    abstract
      pre : (n : ℕ) (u : S₊∙ (suc (suc n)) →∙ F) →
        Period 8 (π'Gr (suc n) F) S.∣ u ∣₂ →
        (x : π' 18 (S₊∙ (suc n))) → Period 8 G (fst (π'∘∙Hom 18 u) (suspMapπ' 17 x))
      pre n u e = S.elim (λ _ → S.isSetPathImplicit) λ v →
        send {n = 8} (Pre.With.At.by v F) S.∣ u ∣₂ e

      powers : Bounds → Exponent 2 (π'Gr 18 A.stage)
      powers b = B.onto (GroupEquiv→GroupHom e) 2
        (down 12 10 19 2 (sphereConnected 11) (0 , refl) (Bounds.nine b) north)
        (λ x → T.∣ invEq (fst e) x , secEq (fst e) x ∣₁)
        where
        e : GroupEquiv (π'Gr 19 (S₊∙ 11)) (π'Gr 18 A.stage)
        e = Cubical.Algebra.Group.MorphismProperties.invGroupEquiv (J.equiv (9 , refl))

  module For (s : S₊∙ 10 →∙ F) (mix : At.R.Small s) (sq : At.K.Small s) where
    private

      module D = At s using (module K; module R)
      h = Pair.f s
      f = π'∘∙Hom 18 h
      g = compGroupHom f (Torsion.scale G (π'-comm 17 {A = F}) 16)
      u = D.K.p
      m = D.R.p

      abstract
        square : (x : π' 19 (S₊∙ 19)) →
          Period 8 G (fst (π'∘∙Hom 18 s) (fst (A.Q.fib→A 18) (fst (π'∘∙Hom 18 A.rim) x)))
        square x = subst (Period 8 G)
          (cong (fst (π'∘∙Hom 18 u)) (secEq e x) ∙ agree x)
          (pre 17 u sq (invEq e x))
          where
          e : π' 18 (S₊∙ 18) ≃ π' 19 (S₊∙ 19)
          e = fst (Stem.step 0 16)
          agree : (z : π' 19 (S₊∙ 19)) → fst (π'∘∙Hom 18 u) z ≡
            fst (π'∘∙Hom 18 s) (fst (A.Q.fib→A 18) (fst (π'∘∙Hom 18 A.rim) z))
          agree = S.elim (λ _ → S.isSetPathImplicit) λ v → SC.pointed conn (u ∘∙ v) (s ∘∙ ((fst , refl) ∘∙ (A.rim ∘∙ v))) refl

        right : Bounds → (x : π' 19 (S₊∙ 10)) → Period 16 G (fst (π'∘∙Hom 18 s) x)
        right b x = multiply G (fst k x) 8 2
          ∙ cong (pos 8 ℤ[ G ]·_) (sym (homPresℤ· k x (pos 2)))
          ∙ T.rec (S.squash₂ _ _) (λ { (v , p) →
            cong (λ z → pos 8 ℤ[ G ]· fst k z) (sym p) ∙ T.rec (S.squash₂ _ _)
              (λ { (w , l) → cong (λ z → pos 8 ℤ[ G ]· fst k (fst (A.Q.fib→A 18) z)) (sym l) ∙ square w })
              (HopfKernel.AttachmentKernel.post-surjective 18 A.rim
                (Con.isConnectedFunSubtr 20 8 _ A.rim-connected) v) })
            (A.Q.Ker-A→B⊂Im-fib→A 18 _ (homPresℤ· (A.Q.A→B 18) x (pos 2) ∙ powers b _))
          where
          k : GroupHom (π'Gr 18 (S₊∙ 10)) G
          k = π'∘∙Hom 18 s

        pre16 : (x : π' 19 (S₊∙ 16)) → Period 8 G (fst (π'∘∙Hom 18 m) x)
        pre16 x = subst (Period 8 G) (cong (fst (π'∘∙Hom 18 m)) (secEq e x))
          (pre 14 m mix (invEq e x))
          where
          e : π' 18 (S₊∙ 15) ≃ π' 19 (S₊∙ 16)
          e = fst (Stem.step 3 10)

        mixed : (z : S₊∙ 19 →∙ Top) → Period 8 G S.∣ h ∘∙ (attach ∘∙ z) ∣₂
        mixed z = subst (Period 8 G)
          (SC.pointed conn (m ∘∙ v) (h ∘∙ (attach ∘∙ z))
            (funExt λ y → cong (fst h ∘ fst attach) (Iso.ret sphere (fst z y))))
          (pre16 S.∣ v ∣₂)
          where
          sphere : Iso (typ Top) (S₊ 16)
          sphere = IsoSphereJoin 6 9
          v : S₊∙ 19 →∙ S₊∙ 16
          v = (Iso.fun sphere , refl) ∘∙ z

    abstract
      killed : Bounds → isContr (π' 19 (S₊∙ 7)) → (x : fst Nineteen.V) → Period 16 G (fst f x)
      killed b seven x = Nineteen.For.reduce g arm cross x
        ∙ cong (fst g ∘ fst Nineteen.i) (isContr→isProp seven _ (1π' 19))
        ∙ pres1 (snd (compGroupHom Nineteen.i g))
        where
        arm : (z : π' 19 (S₊∙ 10)) → isInKer g (fst Nineteen.j z)
        arm = S.elim (λ _ → S.isSetPathImplicit) λ z →
          cong (pos 16 ℤ[ G ]·_) (SC.pointed conn (h ∘∙ (R ∘∙ z)) (s ∘∙ z) refl)
          ∙ right b S.∣ z ∣₂
        cross : (z : π' 19 Top) → isInKer g (fst Nineteen.cross z)
        cross = S.elim (λ _ → S.isSetPathImplicit) λ z →
          multiply G S.∣ h ∘∙ (attach ∘∙ z) ∣₂ 2 8 ∙ cong (pos 2 ℤ[ G ]·_) (mixed z) ∙ rUnitℤ· G (pos 2)

private module RimTernaryKernel where
  -- The exceptional mixed term in the sixteenth group of the rim
  -- fibre dies at three. The required input is the desuspension of
  -- the ternary α₁β₁ class on S⁵.

  open import Cubical.Algebra.Group.Morphisms
  open import RelativeMultiple using (Killed)
  open import PrimaryHeight using (cancel)

  private module TernaryDescent where
    -- A ternary quotient of X is detected on the image of i if the
    -- composite p ∘ k ∘ i covers doubles, k has a 3-divisible kernel
    -- and the kernel of p has exponent two.
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import ThreeByThree using (send; Period)
    open import MultipleLift using (Divides)
    open import StemSeven.TorsionTransfer using (inverse)
    import TorsionLifts
    open IsGroupHom

    module At {A X Y Z G : Group₀} (i : GroupHom A X)
        (k : GroupHom X Y) (p : GroupHom Y Z) (f : GroupHom X G)
        (lift-k : Divides 3 k)
        (small : (y : fst Y) → isInKer p y → Period 2 Y y)
        (three : (x : fst X) → Period 3 G (fst f x))
        (kill : (x : fst X) → isInIm i x → isInKer f x) where
      read = compGroupHom k p
      private
        module X = GroupStr (snd X)
        module Z = GroupStr (snd Z)
        module G = GroupStr (snd G)
        abstract
          initial : (x : fst X) → isInKer k x → isInKer f x
          initial x t = T.rec (G.is-set _ _) (λ { (v , r) → cong (fst f) (sym r)
            ∙ homPresℤ· f v (pos 3) ∙ three v }) (TorsionLifts.kernel k 3 lift-k x t)

          passes : (x : fst X) → isInKer read x → isInKer f x
          passes x t = cancel {G} 3 2 (inverse 3 2 2 1 refl) _ (three x)
            (sym (homPresℤ· f x (pos 2)) ∙ initial _ (homPresℤ· k x (pos 2) ∙ small _ t))

          agrees : (x y : fst X) → fst read x ≡ fst read y → fst f x ≡ fst f y
          agrees x y t = GroupTheory.·CancelR G (G.inv (fst f y))
            (sym (pres· (snd f) x _ ∙ cong (fst f x G.·_) (presinv (snd f) y))
              ∙ passes (x X.· X.inv y)
                (pres· (snd read) _ _ ∙ cong₂ Z._·_ t (presinv (snd read) y) ∙ Z.·InvR _)
              ∙ sym (G.·InvR _))

      abstract
        zero : ((z : fst Z) → isInIm (compGroupHom i read) (pos 2 ℤ[ Z ]· z)) →
          (x : fst X) → isInKer f x
        zero cover x = cancel {G} 3 2 (inverse 3 2 2 1 refl) _ (three x)
          (T.rec (G.is-set _ _) (λ { (v , t) → sym (homPresℤ· f x (pos 2))
             ∙ agrees _ (fst i v) (homPresℤ· read x (pos 2) ∙ sym t)
             ∙ kill _ T.∣ v , refl ∣₁ }) (cover (fst read x)))

  open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupIso→GroupHom; GroupIso→GroupEquiv; invGroupIso)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemSeven.TorsionTransfer using (module Torsion; inverse)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import ThreeByThree using (send; Period; Reflects)
  open import PeriodCharts using (along)
  open import SevenFibreHopf using (module Adj)
  open import StemSeven.JamesReading using (module M)
  open import FifthCubicInvariant using (James; Agreement; exists)
  open import FifthCubicFibre using (Over)
  import FifthCubicBridge as Bridge

  open IsGroupHom

  F = π'Gr 15 M.Q.fib
  J₂ = π'Gr 16 M.stage
  H = π'Gr 17 (S₊∙ 5)
  i = M.Q.A→B 16
  δ = M.Q.B→fib 15
  E = suspMapπ'Hom {A = S₊∙ 4} 16
  Cover = (x : fst H) → isInIm E (pos 2 ℤ[ H ]· x)
  Bound = (v : fst F) → pos 24 ℤ[ F ]· (pos 2 ℤ[ F ]· (pos 16 ℤ[ F ]· v)) ≡ 1π' 16

  module Given (cover : Cover) (bound : Bound) (loops : Killed 2 (π'Gr 18 (S₊∙ 13))) where
    private
      module A = Adj (S₊∙ 12)
      module V = M.InDegree 16 using (adj; realize-bottom)
      scale = Torsion.scale F (π'-comm 14 {A = M.Q.fib}) 256
      f = compGroupHom δ scale

      abstract
        ternary : (x : fst J₂) → Period 3 F (fst f x)
        ternary x = sym (multiply F a 3 256) ∙ multiply F a 24 32
          ∙ cong (pos 24 ℤ[ F ]·_) (multiply F a 2 16) ∙ bound a
          where a : fst F
                a = fst δ x

        killed : (x : fst J₂) → isInIm i x → isInKer f x
        killed x im = cong (fst scale) (M.Q.Im-A→B⊂Ker-B→fib 15 x im) ∙ pres1 (snd scale)

      module On (h : James) (a : Agreement h) (s : Over h) (e : Bridge.On.Base h a s) where
        module B = Bridge.On.By h a s e using (module F; module J; j; same)
        module Q = B.F
        k = π'∘∙Hom 16 B.j
        p = compGroupHom (Q.fib→A 16) (GroupIso→GroupHom V.adj)
        Y = π'Gr 16 Q.fib
        abstract
          small : (y : fst Y) → isInKer p y → Period 2 Y y
          small y t = T.rec (S.squash₂ _ _) (λ { (v , q) →
            subst (Period 2 Y) q (send {n = 2} (Q.B→fib 16) v
              (along 2 (GroupIso→GroupEquiv (invGroupIso (A.adj 17))) loops v)) })
            (Q.Ker-fib→A⊂Im-B→fib 16 y (isoFunInjective (fst V.adj) _ _ (t ∙ sym (pres1 (snd V.adj)))))

          zero : (x : fst J₂) → isInKer f x
          zero = TernaryDescent.At.zero i k p f (B.J.divides 13 1 refl) small ternary killed
            (λ z → T.map (λ { (v , q) → v , cong (Iso.fun (fst V.adj)) (B.same 16 (fst i v))
              ∙ V.realize-bottom v ∙ q }) (cover z))

    abstract
      small : (x : fst J₂) → Period 256 F (fst δ x)
      small x = T.rec (S.squash₂ _ _) (λ { (h , a) → T.rec (S.squash₂ _ _)
        (λ { (s , e) → On.zero h a s e x }) (Bridge.On.marked h a) }) exists

      reflects : Reflects 3 (M.Q.fib→A 15)
      reflects v t g = cancel {F} 3 256 (inverse 3 256 1 85 refl) v t
        (T.rec (S.squash₂ _ _) (λ { (x , q) → subst (Period 256 F) q (small x) })
          (M.Q.Ker-fib→A⊂Im-B→fib 15 v g))

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.JamesReading using (module M)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import RelativeMultiple using (Killed)
open import PeriodCharts using (period; along; both)
open import ChosenCharts using (C; module All)
open import ThirteenBottomComplete using (eighteen-five)
open import ThirteenJamesTorsion using () renaming (period to james)
open import MarkedSixth using (sixth-stem)
open import TwelfthIntegral using (seven)
open import RimSpheresComplete using (bounds)
open import RimAxisSquare using (F; module Pair; module At)
open import RimAxisCover using (cover; Covers)
module K = RimTernaryKernel
import ThirteenOddSpheres as Odd
import AlphaBetaFive as Beta
import AlphaBetaRise as Rise
import RimProjection

import RimDirection
import CrossAttachment as Cx
import RimCrossPeriod
import CrossBound
import SuspendedClasses as SC
open IsGroupHom

private
  module A = All RimProjection.complete

  module U = GroupStr (snd (π'Gr 16 (S₊∙ 4)))
  module V = GroupStr (snd K.H)
  p = M.Q.fib→A 15
  G = π'Gr 18 F
  abstract
    six : Killed 6 K.H
    six = along 6 eighteen-five (both 6 (both 6 (period 2 2) (period 1 3)) (period 1 3))

    covers : K.Cover
    covers x = T.∣ pos (fst j) ℤ[ π'Gr 16 (S₊∙ 4) ]· U.inv Rise.first ,
      homPresℤ· K.E (U.inv Rise.first) (pos (fst j))
      ∙ cong (pos (fst j) ℤ[ K.H ]·_) (presinv (snd K.E) _ ∙ cong V.inv Beta.on-first)
      ∙ cong fst (secEq (fst Odd.Five.chart) z) ∣₁
      where
      z : fst Odd.Five.Odd.group
      z = pos 2 ℤ[ K.H ]· x , sym (multiply K.H x 3 2) ∙ six x
      j : fst (C 3)
      j = invEq (fst Odd.Five.chart) z

    two : Killed 2 (π'Gr 18 (S₊∙ 13))
    two = along 2 (sixth-stem 5) (period 1 1)

    eight : Killed 8 (π'Gr 12 (S₊∙ 4))
    eight = along 8 A.thirteen-four (both 8 (period 1 4) (both 8 (period 1 4) (period 1 4)))

  module D = K.Given covers james two using (reflects)

  module AtAxis (s : S₊∙ 10 →∙ F) where
    module R = At s
    h = Pair.f s
    x = ST.∣ R.R.p ∣₂
    abstract
      mixed : R.R.Small
      mixed = D.reflects _ (sym (multiply K.F x 3 8) ∙ RimCrossPeriod.killed h)
        (homPresℤ· p x (pos 8)
        ∙ cong (pos 8 ℤ[ π'Gr 15 (S₊∙ 4) ]·_)
          (SC.pointed (isConnectedSubtr 3 2 (sphereConnected 4))
            (RimDirection.Relative.projection ∘∙ R.R.p)
            ((RimDirection.Relative.projection ∘∙ h) ∘∙
              (Cx.attach ∘∙ (≃∙map RimDirection.Relative.sphere ∘∙ idfun∙ (S₊∙ 16)))) refl)
        ∙ CrossBound.eight (RimDirection.Relative.projection ∘∙ h) RimDirection.Relative.z)

    module Bound = RimAxisPeriods19.For s mixed (R.eight eight mixed) using (killed)
    abstract
      controls : Covers s → Killed 2048 G
      controls c y = multiply G y 16 128 ∙ T.rec (ST.squash₂ _ _) (λ { (v , t) →
        cong (pos 16 ℤ[ G ]·_) (sym t) ∙ Bound.killed bounds seven v }) (Covers.nineteen c y)

abstract
  killed : Killed 2048 G
  killed y = T.rec (ST.squash₂ _ _) (λ { (s , c) → AtAxis.controls s c y }) (cover bounds)

-- These two extensions also define the comparison in degree 20.
module Products (s : S₊∙ 10 →∙ F) where
  private module Y = At s using (module K; module R; eight)
  abstract
    mixed : Y.R.Extends
    mixed = Y.R.extend (AtAxis.mixed s)
    square : Y.K.Extends
    square = Y.K.extend (Y.eight eight (AtAxis.mixed s))
