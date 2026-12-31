{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyThirteenInput where

-- The involution on σ₂₄ vanishes on the first stem. Its third
-- suspension is the involution on the specified σ₂₇.

open import Cubical.Foundations.Pointed
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')

private module EvenBoundaryLift where
  -- A connecting class in the image of an even degree admits a
  -- period-two lift after a suspended involution that kills η.

  open import Cubical.Algebra.Group.Morphisms

  private module MooreBoundaryLift where
    -- A nullity of the loop-to-fibre boundary on the entire parameter
    -- space supplies a lift of the same period on its bottom sphere.
    open import Cubical.Foundations.Prelude hiding (lift; lower; Lift)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Nat using (ℕ; suc; _+_)
    open import Cubical.Data.Sigma using (_×_)
    import Cubical.HITs.Susp
    open import Cubical.HITs.Sn using (S₊∙)
    open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
    open import HopfInvariantOne.Geometry.BoundaryFiber using (module BoundaryFiber)
    open import HopfInvariantOne.Geometry.FiberSquareNaturality using (boundary)
    open import HopfInvariantOne.Geometry.FiniteEMLifting using (module PointedLift)
    open import LowMooreAdjoint using (S; s; up; down; natural; cancel; composition)
    open import LoopSquareNatural using (lower)
    open import SuspendedCofiber using (module Additivity)
    open import SuspendedClasses using (normalize)
    open import ThreeByThree using (send; Period)
    open ST using (∣_∣₂)

    module Over {X Y : Pointed₀} (f : X →∙ Y) where
      private
        module K = BoundaryFiber f using (canonical-equivalence; projection-square)
        β = boundary f
        d = ≃∙map K.canonical-equivalence
        abstract
          loop : {D : Pointed₀} (h : D →∙ Ω Y) (q : β ∘∙ h ≡ const∙ _ _) →
            Σ[ a ∈ (D →∙ Ω X) ] Ω→ f ∘∙ a ≡ h
          loop h q = d ∘∙ L.pointed-lift , sym (∘∙-assoc (Ω→ f) d L.pointed-lift)
            ∙ cong (_∘∙ L.pointed-lift) K.projection-square ∙ L.lift-square
            where module L = PointedLift β h q

          project : {D : Pointed₀} (a : D →∙ Ω X) → f ∘∙ up a ≡ up (Ω→ f ∘∙ a)
          project a = sym (cancel (f ∘∙ up a)) ∙ cong up
            (lower f (up a) ∙ cong (Ω→ f ∘∙_) (Iso.ret Cubical.HITs.Susp.ΩSuspAdjointIso a))

      module At {M : Pointed₀} (n p : ℕ) (i : S₊∙ (suc n) →∙ M)
                (order : Period p (π'Gr n M) ∣ i ∣₂) where
        U = π'Gr (2 + n) X
        V = π'Gr (2 + n) Y
        Lift : fst V → Type₀
        Lift y = T.∥ Σ[ x ∈ fst U ] Period p U x × (fst (π'∘∙Hom (2 + n) f) x ≡ y) ∥₁
        private
          abstract
            bottom : Period p (π'Gr (suc n) (S M)) ∣ s i ∣₂
            bottom = subst (Period p (π'Gr (suc n) (S M))) (sym (cong ∣_∣₂ (normalize n i)))
              (send {n = p} (suspMapπ'Hom {A = M} n) _ order)

            restrict : (g : S M →∙ Ω X) → Period p U ∣ up (g ∘∙ s i) ∣₂
            restrict g = send {n = p} (Additivity.step (suc n) X) ∣ g ∘∙ s i ∣₂
              (send {n = p} (π'∘∙Hom (suc n) g) _ bottom)

        module By (m : ℕ) (b : M →∙ S₊∙ (suc m)) where
          W = π'Gr (2 + m) Y
          δ = ST.map (λ (a : S₊∙ (3 + m) →∙ Y) → β ∘∙ down {X = S₊∙ (2 + m)} a)
          t = suspMap n (b ∘∙ i)
          u = suspMap (suc n) t
          private
            abstract
              compare : (a : S₊∙ (3 + m) →∙ Y) (g : S M →∙ Ω X) →
                Ω→ f ∘∙ g ≡ down {X = S₊∙ (2 + m)} a ∘∙ s b → f ∘∙ up (g ∘∙ s i) ≡ a ∘∙ u
              compare a g h = project (g ∘∙ s i)
                ∙ cong up (sym (∘∙-assoc (Ω→ f) g (s i)) ∙ cong (_∘∙ s i) h
                  ∙ ∘∙-assoc (down {X = S₊∙ (2 + m)} a) (s b) (s i) ∙ cong (down {X = S₊∙ (2 + m)} a ∘∙_)
                    (sym (composition b i) ∙ normalize n (b ∘∙ i)))
                ∙ natural (down {X = S₊∙ (2 + m)} a) t ∙ cong₂ _∘∙_ (cancel a) (normalize (suc n) t)

          abstract
            lift : (x : fst W) → ST.map (_∘∙ s b) (δ x) ≡ ∣ const∙ _ _ ∣₂ →
              Lift (ST.map (_∘∙ u) x)
            lift = ST.elim {B = λ x → ST.map (_∘∙ s b) (δ x) ≡ ∣ const∙ _ _ ∣₂ → Lift (ST.map (_∘∙ u) x)} (λ _ → isProp→isSet (λ _ _ → funExt λ _ → T.squash₁ _ _))
              λ a h → T.map (λ q → let g = loop (down {X = S₊∙ (2 + m)} a ∘∙ s b) q in
                ∣ up (fst g ∘∙ s i) ∣₂ , restrict (fst g) , cong ∣_∣₂ (compare a (fst g) (snd g)))
                (Iso.fun ST.PathIdTrunc₀Iso (sym (cong ∣_∣₂ (∘∙-assoc β (down {X = S₊∙ (2 + m)} a) (s b))) ∙ h))

  private module SuspendedMooreExtension where
    -- For a Moore extension b of a class x, pullback by Σb kills p
    -- times the identity whenever x is zero on the first stem.

    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Nat.Order using (_≤_)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    import Puppe

    private module MooreExtensionPeriod where
      -- An extension into a loop space has the expected period if its
      -- restriction kills the first homotopy group above the bottom.
      -- First factor the multiple of the universal adjoint through the top
      -- cell, then use Freudenthal and the bottom-surjectivity hypothesis.
      open import Cubical.Data.Nat using (ℕ; suc; _+_)
      open import Cubical.Data.Unit using (tt)
      open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
      open import Cubical.HITs.Susp using (toSuspPointed; ΩSuspAdjointIso)
      open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→pres∙)
      open import Cubical.Homotopy.Connected
      open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
      open import Cubical.Algebra.Group.Exact using (ker∈im)
      open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
      open import HopfKernel.AttachmentKernel using (post-surjective)
      open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)
      open import LowMooreAdjoint using (S; up)
      open import LoopSquareNatural using (loop-ext; unit)
      open import SuspendedCofiber using (module Additivity)
      open import ThreeByThree using (send; Period)
      open ST using (∣_∣₂)

      module At (n p : ℕ) (d : S₊∙ (suc n) →∙ S₊∙ (suc n))
          (mark : ∣ d ∣₂ ≡ pos p ℤ[ π'Gr n (S₊∙ (suc n)) ]· ∣ idfun∙ _ ∣₂)
          (range : suc (suc n) + 1 ≤ suc n + suc n) where
        module C = PointedArrow d
        M = C.Cofiber
        i = C.quotient
        j = π'∘∙Hom (suc n) i

        private
          module L = Puppe.Loops (S M)
          module Q = L.Sequence d using (at-cone; collapse; restrict)
          u = toSuspPointed M
          q = π'∘∙Hom (suc n) u
          abstract
            connected : isConnected (suc (suc n)) (typ M)
            connected = isConnectedCofib n {f = fst d}
              (isConnectedFunCancel' (fst d) (λ _ → tt) (suc n)
                (isConnected→isConnectedFun _ (sphereConnected (suc n)))
                (isConnected→isConnectedFun _ (isConnectedSubtr (suc n) 1 (sphereConnected (suc n)))))

            onto : isSurjective q
            onto = post-surjective (suc n) u (isConnectedFun≤ _ _ _ range (isConnectedσ n {A = M} connected))

        abstract
          bottom : Period p (π'Gr n M) ∣ i ∣₂
          bottom = sym (cong (pos p ℤ[ π'Gr n M ]·_) (cong ∣_∣₂ (∘∙-idˡ i)))
              ∙ sym (homPresℤ· (π'∘∙Hom n i) ∣ idfun∙ _ ∣₂ (pos p))
              ∙ cong (fst (π'∘∙Hom n i)) (sym mark) ∙ cong ∣_∣₂ C.quotient-null

        private
          abstract
            factors : isInIm Q.collapse (pos p ℤ[ L.H M ]· ∣ u ∣₂)
            factors = ker∈im (Q.at-cone _) (homPresℤ· Q.restrict ∣ u ∣₂ (pos p)
              ∙ homPresℤ· (Additivity.start n (S M)) ∣ u ∘∙ i ∣₂ (pos p)
              ∙ send {n = p} (π'∘∙Hom n u) ∣ i ∣₂ bottom)

        module Into {Y : Pointed₀} (b : M →∙ Ω Y) where
          module R = Puppe.Loops Y using (H; pull)
          private
            f = up b
            h = Ω→ f
            g = π'∘∙Hom (suc n) h
            push : GroupHom (L.H M) (R.H M)
            fst push = ST.map (h ∘∙_)
            snd push = makeIsGroupHom (ST.elim2 (λ _ _ → ST.isSetPathImplicit) λ a b′ →
              cong ∣_∣₂ (loop-ext λ x → Ω→pres∙ f (fst a x) (fst b′ x)))

            abstract
              triangle : h ∘∙ u ≡ b
              triangle = sym (unit f) ∙ Iso.ret ΩSuspAdjointIso b

              natural : (w : fst (π'Gr (suc n) (Ω (S M)))) →
                fst push (fst Q.collapse w) ≡ fst (R.pull (connecting∙ (fst d))) (fst g w)
              natural = ST.elim (λ _ → ST.isSetPathImplicit) λ a →
                cong ∣_∣₂ (sym (∘∙-assoc h a (connecting∙ (fst d))))

              compose : (x : fst (π'Gr (suc n) (S₊∙ (suc n)))) →
                fst g (fst q (fst j x)) ≡ fst (π'∘∙Hom (suc n) (b ∘∙ i)) x
              compose = ST.elim (λ _ → ST.isSetPathImplicit) λ a → cong ∣_∣₂
                (sym (∘∙-assoc h u (i ∘∙ a)) ∙ cong (_∘∙ (i ∘∙ a)) triangle ∙ sym (∘∙-assoc b i a))

          abstract
            period : isSurjective j →
              ((x : fst (π'Gr (suc n) (S₊∙ (suc n)))) → isInKer (π'∘∙Hom (suc n) (b ∘∙ i)) x) →
              Period p (R.H M) ∣ b ∣₂
            period cover kill = cong (pos p ℤ[ R.H M ]·_) (sym (cong ∣_∣₂ triangle))
              ∙ sym (homPresℤ· push ∣ u ∣₂ (pos p)) ∙ T.rec (ST.squash₂ _ _)
                (λ { (v , t) → cong (fst push) (sym t) ∙ natural v
                  ∙ cong (fst (R.pull (connecting∙ (fst d)))) (zero v)
                  ∙ IsGroupHom.pres1 (snd (R.pull (connecting∙ (fst d)))) }) factors
              where
              zero : (v : fst (π'Gr (suc n) (Ω (S M)))) → isInKer g v
              zero v = T.rec (ST.squash₂ _ _) (λ { (w , a) → T.rec (ST.squash₂ _ _)
                (λ { (x , c) → cong (fst g) (sym (cong (fst q) c ∙ a)) ∙ compose x ∙ kill x }) (cover w) }) (onto v)

    open import Cubical.Foundations.GroupoidLaws using (lUnit)
    open import Cubical.Data.Nat using (ℕ; suc; _+_; _∸_)
    open import Cubical.Data.Sigma using (ΣPathP)
    open import Cubical.HITs.Sn using (S₊∙)
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.Homotopy.Group.SuspensionMap using (botᵣ⁻)
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
    open import LowMooreAdjoint using (S; s; up; down; natural; cancel; up-zero)
    open import LoopSquareNatural using (loop-ext)
    open import ThreeByThree using (Period)
    import MooreCyclic

    open ST using (∣_∣₂)

    module At (m k : ℕ)
        (r : 2 + m + 1 ≤ 2 + m + suc m) (t : 3 + m + 1 ≤ 2 + m + suc m)
        (u : 1 ≤ ((m + suc m) ∸ m)) (v : 1 ≤ ((m + suc m) ∸ suc m))
        (w : 3 + m + 1 ≤ 2 + m + (2 + m)) where
      p = suc k
      n = suc m
      module A = MooreCyclic.Model m p
      module V = A.At m r t u v using (module B; G; H; high)
      module B = A.L.First r u
      module D = MooreExtensionPeriod.At n p A.g A.U.suspended w
      open D public using (i; M)
      module C = D.C

      private
        abstract
          onto : isSurjective D.j
          onto x = T.map (λ { (z , a) → z ,
              cong {x = i} {y = A.C.bottom} (λ j → fst (π'∘∙Hom (suc n) j) z)
                (ΣPathP (refl , sym (lUnit (snd A.C.bottom)))) ∙ a ∙ GroupStr.·IdR (snd V.G) x })
            (V.B.lift-bottom 1 (λ y h → GroupStr.·IdR (snd V.H) y ∙ B.cancel k y (V.high y h)) x)

      module For (a : ℕ) where
        X = S₊∙ (suc a)
        module R = Puppe.Loops (S X) using (H; pull)
        Z = π'Gr (suc a) (S X)
        one = ∣ idfun∙ (S X) ∣₂
        read : (M →∙ X) → GroupHom Z (R.H M)
        read b = compGroupHom (GroupEquiv→GroupHom (Puppe.Spheres.sphere X a)) (R.pull b)
        U = π'Gr n X
        Ext : fst U → Type₀
        Ext x = T.∥ Σ[ b ∈ (M →∙ X) ] ∣ b ∘∙ i ∣₂ ≡ x ∥₁
        Off : fst U → Type₀
        Off x = (z : S₊∙ (2 + n) →∙ S₊∙ (suc n)) → ST.map (_∘∙ z) x ≡ 1π' _

        abstract
          extend : (x : fst U) → Period p U x → Ext x
          extend = ST.elim (λ _ → isProp→isSet (λ _ _ → funExt λ _ → T.squash₁ _ _))
            (λ f h → T.map (λ q → C.specified-extension f q ,
              cong ∣_∣₂ (C.specified-extension-codomain f q)) (Iso.fun ST.PathIdTrunc₀Iso
              (cong (fst (π'∘∙Hom n f)) A.U.suspended
              ∙ homPresℤ· (π'∘∙Hom n f) ∣ idfun∙ _ ∣₂ (pos p)
              ∙ cong (pos p ℤ[ U ]·_) (cong ∣_∣₂ (∘∙-idˡ f)) ∙ h)))

          period : (b : M →∙ X) → Off ∣ b ∘∙ i ∣₂ → Period p (R.H M) (fst (read b) one)
          period b off = D.Into.period (h ∘∙ b) onto
            (ST.elim (λ _ → ST.isSetPathImplicit) λ z →
              cong ∣_∣₂ (cong (_∘∙ z) (∘∙-assoc h b i) ∙ ∘∙-assoc h (b ∘∙ i) z)
                ∙ cong (fst (π'∘∙Hom (suc n) h)) (off z)
                ∙ IsGroupHom.pres1 (snd (π'∘∙Hom (suc n) h)))
            where
            h : X →∙ Ω (S X)
            h = botᵣ⁻ {A = X} (suc a) (idfun∙ (S X))

          evaluate : (b : M →∙ X) (x : fst Z) → isInKer (read b) x →
            ST.map (_∘∙ s b) x ≡ ∣ const∙ _ _ ∣₂
          evaluate b = ST.elim (λ _ → isProp→isSet (λ _ _ → funExt λ _ → ST.squash₂ _ _ _ _))
            (λ f h → sym (cong ∣_∣₂ (natural (down f) b ∙ cong (_∘∙ s b) (cancel f)))
              ∙ cong (ST.map up)
                (cong ∣_∣₂ (cong (_∘∙ b) (loop-ext {f = down f} {g = botᵣ⁻ {A = X} (suc a) f} λ _ → refl))
                  ∙ h) ∙ cong ∣_∣₂ up-zero)

  open import Cubical.Foundations.Prelude hiding (lift)
  open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
  open import Cubical.Data.Nat using (ℕ; suc; _+_; _∸_)
  open import Cubical.Data.Nat.Order using (_≤_)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.HITs.Sn using (S₊∙)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import Cubical.Algebra.Group.Base using (Group₀)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
  open import HopfInvariantOne.Geometry.FiberSquareNaturality using (boundary)
  open import HopfStable.PositiveHopf using (degree-basis; degree-basis-at-one)
  open import LowMooreAdjoint using (S; s; down)
  open import ThreeByThree using (Period)
  import CyclicParity

  open ST using (∣_∣₂)

  module At (m : ℕ)
      (r : 2 + m + 1 ≤ 2 + m + suc m) (t : 3 + m + 1 ≤ 2 + m + suc m)
      (u : 1 ≤ ((m + suc m) ∸ m)) (v : 1 ≤ ((m + suc m) ∸ suc m))
      (w : 3 + m + 1 ≤ 2 + m + (2 + m)) (a : ℕ) where
    module A = SuspendedMooreExtension.At m 1 r t u v w using (module D; module For; M; i; n)
    module B = A.For a
    open B public using (Z; U; Off)
    module Over {X Y : Pointed₀} (f : X →∙ Y) (j : S B.X →∙ fiber∙ f)
        {L : Group₀} (P : GroupHom Z L) (chart : GroupEquiv (ℤGroup/ 2) L)
        (mark : fst P B.one ≡ fst (fst chart) (1 , tt)) where
      module R = MooreBoundaryLift.Over.At f A.n 2 A.i A.D.bottom using (module By; Lift; V)
      V = π'Gr (2 + a) Y
      connect : fst V → fst (π'Gr (suc a) (fiber∙ f))
      connect = ST.map (λ x → boundary f ∘∙ down {X = S B.X} x)
      pre : (S₊∙ (2 + m) →∙ B.X) → fst V → fst R.V
      pre g = ST.map (_∘∙ suspMap (2 + m) (suspMap (suc m) g))
      Pair = S₊∙ (2 + m) →∙ B.X

      module Given (x : fst V) (h : fst Z) (even : isInKer P h)
          (trace : fst (π'∘∙Hom (suc a) j) h ≡ connect x) where
        private
          abstract
            zero : (b : A.M →∙ B.X) → Off ∣ b ∘∙ A.i ∣₂ →
              ST.map (_∘∙ s b) (connect x) ≡ ∣ const∙ _ _ ∣₂
            zero b off = cong (ST.map (_∘∙ s b)) (sym trace)
              ∙ natural h ∙ cong (ST.map (j ∘∙_)) (B.evaluate b h read)
              ∙ cong ∣_∣₂ (constantPointed≡ _ (funExt λ _ → snd j))
              where
              read : isInKer (B.read b) h
              read = CyclicParity.At.even (B.read b) P (degree-basis (suc a)) chart B.one
                (fst (fst chart) (1 , tt)) (fst (B.read b) B.one)
                (degree-basis-at-one (suc a)) refl refl mark (B.period b off) h even

              natural : (z : fst Z) → ST.map (_∘∙ s b) (fst (π'∘∙Hom (suc a) j) z)
                ≡ ST.map (j ∘∙_) (ST.map (_∘∙ s b) z)
              natural = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ∣_∣₂ (∘∙-assoc j g (s b))

        abstract
          lift : (c : fst U) → Period 2 U c → Off c →
            T.∥ Σ[ g ∈ Pair ] (∣ g ∣₂ ≡ c) × R.Lift (pre g x) ∥₁
          lift c p off = T.map (λ { (b , e) → b ∘∙ A.i , e ,
            R.By.lift a b x (zero b (subst Off (sym e) off)) }) (B.extend c p)

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; isConnectedSuspMap)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.ClassicalLow using (first)
open import StableStems.Range using (module Stem)
open import StableStems.SeventhRange using (projection)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import SuspensionComposition using (iterate)
open import ThreeByThree using (send; Period)
import StemSeven.EtaPre as Pre

open ST using (∣_∣₂)

module I = EvenBoundaryLift.At 29 (29 , refl) (28 , refl) (29 , refl) (28 , refl) (29 , refl) 23
module D = Chart 239 I.U (seventh-stem 15)
module F = Chart 239 (Stem.G 7 18) (seventh-stem 18)
c = pos 120 ℤ[ I.U ]· D.generator
axis = pos 120 ℤ[ Stem.G 7 18 ]· F.generator
up = iterate 30 23 3

private
  L = π'Gr 31 (S₊∙ 24)
  abstract
    zero : (a : S₊∙ 31 →∙ S₊∙ 30) → ST.map (_∘∙ suspMap 30 a) c ≡ 1π' _
    zero a = let g = Pre.With.At.by a (S₊∙ 24) in
      homPresℤ· g D.generator (pos 120)
      ∙ multiply L (fst g D.generator) 60 2
      ∙ cong (pos 60 ℤ[ L ]·_) (cong (pos 2 ℤ[ L ]·_) (cong (fst g) (seventh-stem-at-one 15))
        ∙ send {n = 2} (π'∘∙Hom 31 (projection 15)) ∣ suspMap 30 a ∣₂
          (Chart.period 1 _ (first 28) ∣ suspMap 30 a ∣₂))
      ∙ rUnitℤ· L (pos 60)

abstract
  order : Period 2 I.U c
  order = sym (multiply I.U D.generator 2 120) ∙ D.period D.generator

  off : I.Off c
  off z = T.rec (ST.squash₂ _ _) (λ { (a , h) →
    cong (λ j → ST.map (_∘∙ j) c) (sym h) ∙ zero a })
    (isConnectedSuc→isSurjection {n = 0}
      (isConnectedFun≤ 1 _ _ (28 , refl) (isConnectedSuspMap 30 29)) z)

  rises : fst up c ≡ axis
  rises = homPresℤ· up D.generator (pos 120)
    ∙ cong (pos 120 ℤ[ Stem.G 7 18 ]·_)
      (cong (fst up) (seventh-stem-at-one 15) ∙ sym (seventh-stem-at-one 18))
