{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthFibrePair where

-- The two columns of the comparison have the same lift to the
-- doubled James fibre. Both lie in the S³ summand, on which the
-- projection is monic by the double suspension calculation.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import FiveFibre using (James; Agreement)

private module FifthFibreCross where
  -- Choose the right nullhomotopy of the lifted symbol by suspending
  -- a symbol on S³. The adjacent shuffle now lands in the bottom S³
  -- summand, with no computation of the quaternionic projection.

  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)

  private module FifthFibreOrder where
    -- Every value of ⟨j′,W₄η,η²⟩ in the doubled James fibre projects
    -- to the marked involution on S⁵ after multiplying by fifteen.

    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
    open import Cubical.Homotopy.Group.LES using (module π'LES)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
    open import ThreeByThree using (Period)

    private module FifthFibreMirror where
      -- The two James fibres separate the same left-null test. The square
      -- W₄η survives in the ordinary fibre but lifts to zero after doubling.
      open import Cubical.Foundations.GroupoidLaws using (rUnit)
      open import Cubical.Data.Sigma using (ΣPathP)
      open import FifthSquareLine using (w; bottom; middle)
      open import FifthEtaReflection using (a; Y; reflects; binary)
      open import FifthDoubleLoop using (X; j; D; d; action; double; A)
      import HigherStems.Toda as Toda
      import FifthSquareLine as L
      import FiveFibre as F
      import TodaFibreReflection as R
      open IsGroupHom

      module B = Toda.Bracket j w a
      module With (h : James) (p : Agreement h) where
        private
          module C = L.On h p
          module N = C.J.Test w a reflects
          V = π'Gr 10 Y
          read = π'∘∙Hom 10 h
          read₂ = π'∘∙Hom 10 (h ∘∙ D)

        abstract
          reads : (x : fst A) → B.Member x → Period 2 V (fst read x)
          reads x m = T.rec (S.squash₂ _ _) (λ { (k , e) →
            cong (pos 2 ℤ[ V ]·_) (sym e) ∙ binary k }) (N.factor x m)

          nonzero : (x : fst A) → B.Member x → ¬ isInKer read x
          nonzero x m z = C.lives (N.reflect x m z)

          killed : (x : fst A) → B.Member x → isInKer read₂ x
          killed x m = expand x ∙ cong (fst read) (double x)
            ∙ homPresℤ· read x (pos 2) ∙ reads x m
            where
            expand : (u : fst A) → fst read₂ u ≡ fst read (fst (π'∘∙Hom 10 D) u)
            expand = S.elim (λ _ → S.isSetPathImplicit) λ g → cong ∣_∣₂ (∘∙-assoc h D g)

          null : (h ∘∙ D) ∘∙ j ≡ const∙ _ _
          null = ∘∙-assoc h D j ∙ cong (h ∘∙_) action ∙ sym (∘∙-assoc h j d)
            ∙ cong (_∘∙ d) (F.On.bottom-null h p) ∙ ΣPathP (refl , sym (rUnit refl))

        module J = R.Along (h ∘∙ D) j null
        module M = J.Test w a reflects

        abstract
          lift-zero : ∣ J.inclusion ∘∙ w ∣₂ ≡ 1π' 8
          lift-zero = T.rec (S.squash₂ _ _) (λ { (x , m) → M.reflect x m (killed x m) })
            (B.from-null-classes bottom middle)

    open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
    open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
    open import StemSeven.Cyclic120 using (module Chart)
    open import StemSeven.TorsionTransfer using (inverse)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import UnstableClient using (twelve-five)
    open import FifthSquareLine using (w)
    open import FifthEtaReflection using (a; Y)
    open import FifthDoubleLoop using (X; j; D; A; module L)
    module M = FifthFibreMirror
    import HigherStems.Toda as Toda
    import HigherStems.TodaNaturality as Natural
    import HigherStems.TodaNullVariation as Variation
    import FifthInvolution as V
    import CyclicInvolutionMatch
    open IsGroupHom

    module With (h : James) (p : Agreement h) where
      module N = M.With h p
      module F = π'LES (h ∘∙ D)
      j′ = N.J.inclusion
      project : F.fib →∙ X
      project = fst , refl
      module B = Toda.Bracket j′ w a
      U = π'Gr 10 F.fib
      read = compGroupHom (F.fib→A 10) (L.up 10)

      private
        module Q = Natural.Post project j′ w a
        module C = Variation.SameLeftClass (project ∘∙ j′) j w a
        G = π'Gr 10 Y
        observe = π'∘∙Hom 10 h

        abstract
          nonzero : (x : fst A) → M.B.Member x → ¬ (pos 15 ℤ[ V.A ]· fst (L.up 10) x ≡ 1π' 12)
          nonzero x m z = N.nonzero x m (sym (snd (inverse 2 15 1 7 refl) G (fst observe x)
              (N.reads x m)) ∙ GroupStr.·IdR (snd G) _
            ∙ sym (homPresℤ· observe x (pos 15)) ∙ cong (fst observe) r ∙ pres1 (snd observe))
            where
            r : pos 15 ℤ[ A ]· x ≡ 1π' 11
            r = isoFunInjective (fst (L.adj 10)) (pos 15 ℤ[ A ]· x) (1π' 11)
              (homPresℤ· (L.up 10) x (pos 15) ∙ z ∙ sym (pres1 (snd (L.up 10))))

          image : (x : fst A) → M.B.Member x → pos 15 ℤ[ V.A ]· fst (L.up 10) x ≡ V.u
          image x m = CyclicInvolutionMatch.At.unique 29 twelve-five 15 refl y V.u
              two V.order (nonzero x m) V.nonzero
            where
            y : fst V.A
            y = pos 15 ℤ[ V.A ]· fst (L.up 10) x
            two : Period 2 V.A y
            two = sym (multiply V.A (fst (L.up 10) x) 2 15)
              ∙ Chart.period 29 V.A twelve-five (fst (L.up 10) x)

      abstract
        mark : (x : fst U) → B.Member x → fst read (pos 15 ℤ[ U ]· x) ≡ V.u
        mark x m = homPresℤ· read x (pos 15) ∙ image (fst (F.fib→A 10) x)
          (C.member (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl)) _ (Q.member x m))

  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Foundations.GroupoidLaws using (rUnit)
  open import Cubical.Data.Sigma using (ΣPathP; _×_)
  open import Cubical.HITs.Sn using (S₊; S₊∙; invSphere'≡; invSphere'; sphereConnected)
  open import Cubical.HITs.Susp using (north; south; merid)
  open import Cubical.Homotopy.Connected using (isConnectedSubtr)
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π'; -Π)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import LowProducts using (ν; η²)
  open import StableStems.Vanishing using (fifth-stem)
  open import SuspendedClasses using (pointed)
  open import QuaternionicImage using (D; G; E₃)
  open import FifthSquareLine using (w; below; Line; exists)
  open import FifthEtaReflection using (a)

  import FifthInvolution as V
  import StemSeven.EtaPre as Pre
  import PointedShuffle
  import HigherStems.Toda as Toda
  import TodaSuspension
  open IsGroupHom

  private
    module A = GroupStr (snd G)
    module Inner = Toda.Bracket w a (ν 5)
    module Low (v : S₊∙ 7 →∙ S₊∙ 3) where
      module B = Toda.Bracket v (η² 3) (ν 4)
      module U = TodaSuspension.Between v (η² 3) (ν 4)

    Witness = Σ[ z ∈ fst D ] Inner.Member (A.inv (fst E₃ z))

    abstract
      turns : T.∥ Witness ∥₁
      turns = T.rec T.squash₁ step exists
        where
        step : Line → T.∥ Witness ∥₁
        step (v , t) = T.map (λ { (z , m) → z , Low.U.member-at v w a (ν 5)
          (cong ∣_∣₂ (Pre.With.to-normal v) ∙ t) (cong ∣_∣₂ (Pre.With.to-normal (η² 3)))
          (cong ∣_∣₂ (Pre.With.to-normal (ν 4))) z m })
          (Low.B.from-null-classes v (below v) (isContr→isProp (fifth-stem 0) _ _))

  module With (h : James) (p : Agreement h) where
    module O = FifthFibreOrder.With h p
    open O using (module F; U; j′; module B; read)
    module S₀ = PointedShuffle.For j′ w a (ν 5)
    W = π'Gr 13 F.fib
    pre = Pre.With.At.by (ν 5) F.fib
    from-three = compGroupHom E₃ (π'∘∙Hom 13 j′)

    Match = Σ[ x ∈ fst U ] Σ[ z ∈ fst D ]
      (fst read x ≡ V.u) × (fst pre x ≡ fst from-three z)

    private
      module On (l : B.LeftNull) (m : Inner.LeftNull) (r : Inner.RightNull) where
        module P = S₀.With l m r
        x = B.value (l , m)
        f = Inner.representative m r

        abstract
          sign : ∣ P.reverse ∣₂ ≡ A.inv ∣ f ∣₂
          sign = pointed (isConnectedSubtr 3 2 (sphereConnected 4)) P.reverse (-Π f)
            (funExt λ y → cong (fst f) (sym (invSphere'≡ y)) ∙ inverse y)
            where
            inverse : (y : S₊ 14) → fst f (invSphere' y) ≡ fst (-Π f) y
            inverse north = refl
            inverse south = refl
            inverse (merid y i) = refl

          align : (z : fst D) → Inner.value (m , r) ≡ A.inv (fst E₃ z) →
            fst pre x ≡ fst from-three z
          align z t = cong ∣_∣₂ (cong (B.representative l m ∘∙_) (sym (Pre.With.to-normal (ν 5)))
              ∙ ΣPathP (refl , sym (rUnit refl)) ∙ P.shuffle)
            ∙ cong (fst (π'∘∙Hom 13 j′)) (sign ∙ cong A.inv t ∙ GroupTheory.invInv G (fst E₃ z))

        match : (z : fst D) → Inner.value (m , r) ≡ A.inv (fst E₃ z) → Match
        match z t = (pos 15 ℤ[ U ]· x) , (pos 15 ℤ[ D ]· z) ,
          O.mark x (snd (B.from-choices (l , m))) ,
          homPresℤ· pre x (pos 15) ∙ cong (pos 15 ℤ[ W ]·_) (align z t)
            ∙ sym (homPresℤ· from-three z (pos 15))

    abstract
      matched : T.∥ Match ∥₁
      matched = T.rec T.squash₁ (λ { (z , u) → T.map2
        (λ { l ((m , r) , e) → On.match l m r z e })
        (Iso.fun S.PathIdTrunc₀Iso O.N.lift-zero) u }) turns

open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (bot□)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; isInjective→isMono)
open import LowProducts using (ν; η)
open import FifthSquareLine using (j)
open import FifthDoubleLoop using (X; module L)
open import QuaternionicImage using (D; G; E₃; E₄)
open import HopfLiftDesuspension using (suspend-composite-at)
import ThirdDoubleSuspension as Third
module Cross = FifthFibreCross
import FifthSigmaNuMark as N
import FifthInvolution as V
import FiveClassification as Five
import SixClassification as Six
import ElevenEtaLift

b : π' 14 (S₊∙ 5)
b = invEq (fst Six.suspension) ∣ N.b ∣₂

private
  a : π' 13 (S₊∙ 4)
  a = invEq (fst Five.suspension) b
  first = π'∘∙Hom 12 (η 0)
  next = π'∘∙Hom 13 (η 1)
  last = π'∘∙Hom 14 (η 2)
  u = fst first a

abstract
  right-entry : fst Six.E₅ b ≡ ∣ N.b ∣₂
  right-entry = secEq (fst Six.suspension) ∣ N.b ∣₂

  first-entry : fst (L.up 4) ∣ j ∘∙ η 1 ∣₂ ≡ ∣ η 2 ∣₂
  first-entry = sym (cong ∣_∣₂ (bot□ 4 (η 1)))

private
  abstract
    intermediate : fst E₃ u ≡ fst next b
    intermediate = step a ∙ cong (fst next) (secEq (fst Five.suspension) b)
      where
      step : (x : π' 13 (S₊∙ 4)) → fst E₃ (fst first x) ≡ fst next (fst Five.E₄ x)
      step = S.elim (λ _ → S.isSetPathImplicit) λ g →
        cong ∣_∣₂ (suspend-composite-at 3 12 (η 0) g)

    raised : fst Third.double u ≡ N.right
    raised = cong (fst E₄) intermediate ∙ step b ∙ cong (fst last) right-entry ∙ N.same
      where
      step : (x : π' 14 (S₊∙ 5)) → fst E₄ (fst next x) ≡ fst last (fst Six.E₅ x)
      step = S.elim (λ _ → S.isSetPathImplicit) λ g →
        cong ∣_∣₂ (suspend-composite-at 4 13 (η 1) g)

module With (h : James) (p : Agreement h) where
  module C = Cross.With h p
  module O = C.O
  open C public using (pre; from-three)
  open O public using (module F; read; j′; U)
  left-map = j′ ∘∙ η 1
  left = π'∘∙Hom 13 left-map
  see = compGroupHom (F.fib→A 13) (L.up 13)

  private
    abstract
      lifts : fst left b ≡ fst from-three u
      lifts = through b ∙ cong (fst (π'∘∙Hom 13 j′)) (sym intermediate)
        where
        through : (y : π' 14 (S₊∙ 5)) →
          fst left y ≡ fst (π'∘∙Hom 13 j′) (fst next y)
        through = S.elim (λ _ → S.isSetPathImplicit) λ g → cong ∣_∣₂ (∘∙-assoc j′ (η 1) g)

      bottom : (z : fst D) → fst see (fst from-three z) ≡ fst Third.double z
      bottom z = step (fst E₃ z)
        where
        step : (x : fst G) → fst see (fst (π'∘∙Hom 13 j′) x) ≡ fst E₄ x
        step = S.elim (λ _ → S.isSetPathImplicit) λ g →
          cong (fst (L.up 13)) (cong ∣_∣₂ (→∙Homogeneous≡ {f∙ = O.project ∘∙ (j′ ∘∙ g)} {g∙ = j ∘∙ g} (isHomogeneousPath _ _) refl)) ∙ sym (cong ∣_∣₂ (bot□ 13 g))

      top : (x : fst U) → fst see (fst pre x) ≡ fst N.by-ν (fst read x)
      top = S.elim (λ _ → S.isSetPathImplicit) λ g →
        cong (fst (L.up 13)) (cong ∣_∣₂ (sym (∘∙-assoc O.project g (ν 6))))
          ∙ sym (ElevenEtaLift.natural (S₊∙ 4) (ν 6) ∣ O.project ∘∙ g ∣₂)

      align : (x : fst U) → (z : fst D) → fst read x ≡ V.u →
        fst pre x ≡ fst from-three z → fst left b ≡ fst pre x
      align x z t eq = lifts ∙ cong (fst from-three) (isInjective→isMono Third.double Third.injective {u} {z}
        (raised ∙ cong (fst N.by-ν) (sym t) ∙ sym (top x)
          ∙ cong (fst see) eq ∙ bottom z)) ∙ sym eq

  Pair = Σ[ x ∈ fst U ] (fst read x ≡ V.u) × (fst left b ≡ fst pre x)

  abstract
    pairs : T.∥ Pair ∥₁
    pairs = T.map (λ { (x , z , t , eq) → x , t , align x z t eq }) C.matched
