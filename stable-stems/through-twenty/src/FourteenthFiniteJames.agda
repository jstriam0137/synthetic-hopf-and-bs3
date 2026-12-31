{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenthFiniteJames where

-- A sixteenth multiple comes from the two-letter stage.

private module FourthStageEighteen where
  -- The fourth James cell still costs only a double in degree 18.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
  open import Cubical.Foundations.Equiv using (invEquiv)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Connected
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
  open import Cubical.Algebra.Group.Morphisms using (isInIm)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.JamesDimension using
    (module Stage; Dimension; dim-stage₂; dim-seam₃; dim-sphere; section-connectivity)
  import SyntheticGeometry.Cellular.HomotopyDimension as Dim
  import StemSeven.JamesBoundary as B
  import StemSeven.JamesReading as J
  import StemSeven.JamesFiniteNull as N
  import StemSeven.JamesFinite as F
  import StemSeven.JamesCover as E
  import WordSixteen
  import FibreConeExcision
  import TwelfthThirdCone as K
  import FourthGap
  open import StemThree.TwoPrimaryReadout using (multiply)
  import CharacteristicCone

  X = Ω (S₊∙ 5)
  read = π'∘∙Hom 17 J.read-word
  third = π'∘∙Hom 17 F.read-three

  private
    open Dim using (weaken)

    product : Dimension 12 (S₊ 4 × Stage.𝕁 2)
    product R c = T.map (λ f z → f (fst z) (snd z))
      (dim-sphere (λ x → (y : Stage.𝕁 2) → R (x , y))
        (λ x → section-connectivity 8 dim-stage₂ 5 (λ y → R (x , y)) (λ y → c (x , y))))

    abstract
      third-dimension : Dimension 12 (typ F.three)
      third-dimension = Dim.along-equiv (invEquiv (Stage.𝕁ₙ₊₂≃Pushout 1))
        (Dim.pushout 11 _ _ (weaken (weaken (weaken dim-seam₃))) product
          (weaken (weaken (weaken (weaken dim-stage₂)))))

      dim-two : Dimension 11 (typ J.stage)
      dim-two = Dim.along-equiv (invEquiv B.Two.C≃J₂)
        (weaken (weaken (weaken dim-stage₂)))

      connected : isConnected 3 (typ F.three)
      connected = connectedFunPresConnected 3
        (isConnectedSubtr 3 2 (isConnectedPath 5 (sphereConnected 5) _ _))
        (isConnectedFunSubtr 3 13 _ F.read-three-connected)

      stage : isConnectedFun 12 (fst N.include)
      stage = isConnectedComp _ _ 12 (Stage.isConnectedIncl 4 (sphereConnected 4) 2)
        (isEquiv→isConnected _ (snd B.Two.C≃J₂) 12)

      cone : isConnected 2 (typ K.R.C)
      cone = isConnectedFun→isConnected 2 (isConnectedFunCancel (fst K.incl) (λ _ → tt) 1
        (inrConnected 1 (λ _ → tt) (fst B.third-attaching)
          (isConnected→isConnectedFun 1 (isConnectedSubtr 1 11 (sphereConnected 11))))
        (isConnected→isConnectedFun 2 (connectedFunPresConnected 2
          (isConnectedSubtr 2 1 connected) (isConnectedFunSubtr 2 10 _ stage))))

    module C = CharacteristicCone.Across 12 (fst N.include) stage (pt F.three)
      (isConnectedSubtr 2 1 connected) (fst E.pointed-cover) E.pointed-cover-connected
      using (module Split; fold)

  realize : K.R.C →∙ X
  realize = (λ z → fst F.read-three (C.fold z)) , snd F.read-three
  post = π'∘∙Hom 17 realize

  private
    module V = FourthGap.For F.three F.read-three F.read-three-connected third-dimension
    module W = V.Old.Edge.In 17 (0 , refl) using (exact)

    abstract
      section : (x : π' 18 F.three) → isInIm post (fst third x)
      section = ST.elim (λ _ → isProp→isSet T.squash₁) λ f →
        T.rec T.squash₁ (λ { (s , _) → T.map
          (λ q → ST.∣ (λ z → fst (s (fst f z))) , q ∣₂ , cong ST.∣_∣₂
            (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ z → cong (fst F.read-three) (snd (s (fst f z))))))
          (Dim.inhabited (isConnectedPath 1 cone (fst (s (fst f (pt (S₊∙ 18))))) (pt K.R.C))) })
          (C.Split.extend refl dim-two third-dimension)

  abstract
      agrees : (v : π' 18 J.stage) → fst post (fst (K.L.A→B 17) v) ≡ fst read v
      agrees = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ST.∣_∣₂
        (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x → cong (λ g → fst g (fst u x)) N.read-agrees))

      doubled : (x : π' 18 X) → isInIm post (pos 2 ℤ[ π'Gr 17 X ]· x)
      doubled x = T.rec T.squash₁ (λ { (v , t) → subst (isInIm post) t (section v) })
        (W.exact _ (homPresℤ· (V.Old.Edge.L.A→B 17) x (pos 2) ∙ V.bound _))

private module ThirdStageReflection where
  private module OppositeCells where
    -- A reflection on the bottom sphere reverses any loop-valued
    -- readout after multiplication by the exponents of the two cells.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.GroupoidLaws using (rUnit)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Nat using (ℕ; suc)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
    open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
    open import Cubical.HITs.Susp using (Susp; north; south; merid; congSuspIso)
    import Cubical.HITs.Pushout as P
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.Truncation as Tr
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.Group.Base
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom; isInIm)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import CellObstruction using (Null; free; pointed)
    open import GridSphereReflection using (reflection; reflection-is-negative-id)
    import LineAdjunction
    open ST using (∣_∣₂)
    open IsGroupHom

    B = S₊∙ 5
    L = Ω B
    Period : ℕ → Type₀
    Period n = (v : fst (π'Gr n L)) → pos 2 ℤ[ π'Gr n L ]· v ≡ 1π' (suc n)

    double : typ L → typ L
    double p = p ∙ p
    double∙ : L →∙ L
    double∙ = double , sym (rUnit refl)

    abstract
      twice : (n : ℕ) (u : S₊∙ (suc n) →∙ L) →
        ∣ double∙ ∘∙ u ∣₂ ≡ pos 2 ℤ[ π'Gr n L ]· ∣ u ∣₂
      twice n u = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl
          ∙ LineAdjunction.On.combine B n u u)
        ∙ cong (GroupStr._·_ (snd (π'Gr n L)) ∣ u ∣₂)
          (sym (GroupStr.·IdR (snd (π'Gr n L)) ∣ u ∣₂))

      sphere : (n : ℕ) → Period n → (g : S₊ (suc n) → typ L) → Null (double ∘ g)
      sphere n period g = Tr.rec T.squash₁ (λ p → free (double∙ ∘∙ (g , p))
        (twice n (g , p) ∙ period _)) (fst (isConnectedPath 1
          (isConnectedPath 2 (isConnectedSubtr 3 3 (sphereConnected 5)) _ _) _ _))

    module Cell {A X : Type₀} (a : A → X) where
      collapse : P.cofib a → Susp A
      collapse (P.inl tt) = north
      collapse (P.inr x) = south
      collapse (P.push z i) = merid z i

      module At (h : P.cofib a → typ L) (y : typ L) (p : h ∘ P.inr ≡ (λ _ → y)) where
        factor : Susp A → typ L
        factor north = h (P.inl tt)
        factor south = y
        factor (merid z i) = (cong h (P.push z) ∙ funExt⁻ p (a z)) i
        full : (x : P.cofib a) → h x ≡ factor (collapse x)
        full (P.inl tt) = refl
        full (P.inr x) = funExt⁻ p x
        full (P.push z i) j = compPath-filler (cong h (P.push z)) (funExt⁻ p (a z)) j i

      abstract
        lift-two : (n : ℕ) → Iso (Susp A) (S₊ (suc n)) → Period n →
          (h : P.cofib a → typ L) → Null (h ∘ P.inr) → Null (double ∘ h)
        lift-two n e period h = T.rec T.squash₁ λ { (z , p) → T.map
          (λ { (v , q) → v , funExt λ x → cong double (At.full h z p x
            ∙ cong (At.factor h z p) (sym (Iso.ret e (collapse x)))) ∙ funExt⁻ q (Iso.fun e (collapse x)) })
          (sphere n period (At.factor h z p ∘ Iso.inv e)) }

    module At {C : Pointed₀} (turn : C →∙ C) (i : S₊∙ 4 →∙ C) (h : C →∙ L)
        (act : fst turn ∘ fst i ≡ fst i ∘ fst reflection) where
      combined : C →∙ L
      combined = (λ x → fst h x ∙ fst h (fst turn x)) ,
        cong₂ _∙_ (snd h) (snd (h ∘∙ turn)) ∙ sym (rUnit refl)
      module M = GroupStr (snd (π'Gr 3 L))
      module U = GroupStr (snd (π'Gr 17 L))

      abstract
        bottom : Null (fst combined ∘ fst i)
        bottom = free (LineAdjunction.On.join B 3 a b)
          (cong ∣_∣₂ (LineAdjunction.On.combine B 3 a b)
            ∙ cong (∣ a ∣₂ M.·_) (change ∙ presinv (snd post) ∣ id∙ (S₊∙ 4) ∣₂
              ∙ cong M.inv (cong ∣_∣₂ (∘∙-idˡ a))) ∙ M.·InvR _)
          where
          a : S₊∙ 4 →∙ L
          a = h ∘∙ i
          b : S₊∙ 4 →∙ L
          b = (h ∘∙ turn) ∘∙ i
          post : GroupHom (π'Gr 3 (S₊∙ 4)) (π'Gr 3 L)
          post = π'∘∙Hom 3 a
          change : ∣ b ∣₂ ≡ ∣ a ∘∙ -Π (id∙ (S₊∙ 4)) ∣₂
          change = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) (cong (fst h ∘_) act)
            ∙ cong (a ∘∙_) reflection-is-negative-id)

        anti : Null (double ∘ double ∘ fst combined) →
          (x : π' 18 C) → let read = fst (π'∘∙Hom 17 h) in
            pos 2 ℤ[ π'Gr 17 L ]· (pos 2 ℤ[ π'Gr 17 L ]· (read x U.· read (fst (π'∘∙Hom 17 turn) x))) ≡ U.1g
        anti q = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
          let a = LineAdjunction.On.join B 17 (h ∘∙ u) (h ∘∙ (turn ∘∙ u)) in
          cong (λ z → pos 2 ℤ[ π'Gr 17 L ]· (pos 2 ℤ[ π'Gr 17 L ]· z))
            (cong ∣_∣₂ (sym (LineAdjunction.On.combine B 17 (h ∘∙ u) (h ∘∙ (turn ∘∙ u)))))
          ∙ cong (pos 2 ℤ[ π'Gr 17 L ]·_) (sym (twice 17 a))
          ∙ sym (twice 17 (double∙ ∘∙ a))
          ∙ pointed (double∙ ∘∙ (double∙ ∘∙ a)) (T.map (λ { (v , p) → v , cong (_∘ fst u) p }) q)

  private
    module JamesThirdReflection where
      -- A self-map of the actual Whitehead attachment. It reverses the
      -- bottom four-sphere and the attaching class of the third James cell.
      open import Cubical.Foundations.Prelude
      open import Cubical.Foundations.Pointed
      open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
      open import Cubical.Foundations.Function using (_∘_)
      open import Cubical.HITs.Sn using (S₊; invSphere)
      open import Cubical.HITs.Susp using (suspFun)
      import Cubical.HITs.Pushout as P
      import Cubical.HITs.PropositionalTruncation as T
      open import GridSphereReflection using (reflection)
      import StemSeven.JamesReading as J
      import StemSeven.JamesBoundary as B
      import JamesPolarNaturality as N
      import JamesPolarSign as S

      private
        module A = N.Action S.e using (module V; R; on-bottom; on-boundary)
        module Two = B.Two

        c = Two.C≃J₂
        t = B.third-boundary

      reverse : typ J.stage → typ J.stage
      reverse = invEq c ∘ A.R ∘ fst c

      private
        abstract
          coordinate : (x : S₊ 4) → fst c (P.inr x) ≡ A.V.bottom x
          coordinate x =
            cong (invEq Two.Stage.𝕁₂≃P[X×X←X⋁X→X] ∘ fst Two.M≃J₂push) (retEq Two.M≃C (P.inr x))
            ∙ retEq Two.Stage.𝕁₂≃P[X×X←X⋁X→X] (A.V.bottom x)

          base : (x : S₊ 4) → reverse (P.inr x) ≡ P.inr (suspFun (fst S.e) x)
          base x = cong (invEq c) (cong A.R (coordinate x) ∙ A.on-bottom x
            ∙ sym (coordinate (suspFun (fst S.e) x))) ∙ retEq c (P.inr (suspFun (fst S.e) x))

          align : (x : S₊ 11) → S.h (N.z x) ≡ N.z (S.turn x)
          align x = sym (retEq S.chart (S.h (N.z x)))

          boundary : (x : S₊ 11) → reverse (fst B.third-attaching x) ≡ fst B.third-attaching (S.turn x)
          boundary x = cong (invEq c)
            (cong A.R (secEq c (t x)) ∙ A.on-boundary x ∙ cong A.V.attach (align x) ∙ N.same (S.turn x))

      abstract
        bottom : T.∥ reverse ∘ P.inr ≡ P.inr ∘ fst reflection ∥₁
        bottom = T.map (λ p → funExt base ∙ cong (P.inr ∘_) p) S.bottom

        attaching : T.∥ reverse ∘ fst B.third-attaching ≡ fst B.third-attaching ∘ invSphere ∥₁
        attaching = T.map (λ p → funExt boundary ∙ cong (fst B.third-attaching ∘_) p) S.top
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected; invSphere)
  open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
  open import Cubical.HITs.Susp using (congSuspIso)
  open import Cubical.HITs.Wedge using (fold⋁)
  import Cubical.HITs.Pushout as P
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Connected
  open import Cubical.Homotopy.Group.Base
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import CellObstruction using (Null)
  open import GridSphereReflection using (reflection)
  open import MixedBoundaryAction using (module MixedExcision)
  open MixedExcision using (b)
  open import StemSeven.TorsionTransfer using (module Torsion)
  open import StemThree.TwoPrimaryReadout using (multiply)
  import StemSeven.JamesReading as J
  import StemSeven.JamesBoundary as B

  open IsGroupHom
  private
    module R = JamesThirdReflection
    module Two = OppositeCells.Cell (fold⋁ ∘ J.J₂.W)
    module Three = OppositeCells.Cell (fst B.third-attaching) using (lift-two)
    C = P.cofib∙ (fst B.third-attaching)
    G = π'Gr 17 OppositeCells.L
    module U = GroupStr (snd G)
    scale = Torsion.scale G (π'-comm 16 {A = OppositeCells.L}) 4

    abstract
      connected : isConnected 5 (typ J.stage)
      connected = connectedFunPresConnected 5 {f = fst J.read-word}
        (isConnectedPath 5 (sphereConnected 5) _ _)
        (isConnectedFunSubtr 5 7 _ J.M.read-connected)
      low : isConnectedFun 6 (fst b)
      low = isConnectedFunSubtr 6 2 _ (inrConnected 8 (λ _ → tt)
        (fold⋁ ∘ J.J₂.W) (isConnected→isConnectedFun _
          (isConnectedRetractFromIso 8 (IsoSphereJoin 3 3) (sphereConnected 7))))

      solve : (u v : fst G) → fst scale (u U.· v) ≡ U.1g →
        fst scale (u U.· U.inv v) ≡ pos 8 ℤ[ G ]· u
      solve u v q = pres· (snd scale) u (U.inv v)
        ∙ cong (fst scale u U.·_) (presinv (snd scale) v ∙ sym (GroupTheory.·CancelR G (fst scale v)
          (sym (pres· (snd scale) u v) ∙ q ∙ sym (U.·InvL _))))
        ∙ cong (fst scale u U.·_) (sym (U.·IdR (fst scale u)))
        ∙ sym (multiply G u 2 4)

  module Read (six : (x : π' 17 (S₊∙ 11)) → pos 2 ℤ[ π'Gr 16 (S₊∙ 11) ]· x ≡ 1π' 17)
    (nine : OppositeCells.Period 7) (thirteen : OppositeCells.Period 11) (h : C →∙ OppositeCells.L) where
    read = π'∘∙Hom 17 h
    private
      module At (a : R.reverse ∘ fst b ≡ fst b ∘ fst reflection)
        (w : R.reverse ∘ fst B.third-attaching ≡ fst B.third-attaching ∘ invSphere) where
        r : J.stage →∙ J.stage
        r = R.reverse , funExt⁻ a (ptSn 4)
        module M = MixedExcision.On six B.third-attaching connected low r w a
        module P₀ = OppositeCells.At M.turn (M.include ∘∙ b) h (cong (M.E.p ∘_) a) using (anti; bottom; combined)
        module Y = GroupStr (snd M.B.H)
        abstract
          vanishes : Null (OppositeCells.double ∘ OppositeCells.double ∘ fst P₀.combined)
          vanishes = Three.lift-two 11 (Cubical.Foundations.Isomorphism.idIso) thirteen
            (OppositeCells.double ∘ fst P₀.combined)
            (Two.lift-two 7 (congSuspIso (IsoSphereJoin 3 3)) nine (fst P₀.combined ∘ P.inr) P₀.bottom)

          image : (x : fst M.B.H) → fst read (pos 2 ℤ[ M.B.H ]· M.difference (pos 2 ℤ[ M.B.H ]· x)) ≡
            pos 8 ℤ[ G ]· fst read x
          image x = homPresℤ· read _ (pos 2)
            ∙ cong (pos 2 ℤ[ G ]·_) (pres· (snd read) _ _
              ∙ cong₂ U._·_ (homPresℤ· read x (pos 2))
                (presinv (snd read) _
                  ∙ cong U.inv (cong (fst read) (homPresℤ· M.actionC x (pos 2))
                    ∙ homPresℤ· read _ (pos 2))))
            ∙ combine _ _
            ∙ solve _ _ (multiply G _ 2 2 ∙ P₀.anti vanishes x)
            where
            two : Cubical.Algebra.Group.Morphisms.GroupHom G G
            two = Torsion.scale G (π'-comm 16 {A = OppositeCells.L}) 2
            combine : (u v : fst G) → fst two (fst two u U.· U.inv (fst two v)) ≡
              fst scale (u U.· U.inv v)
            combine u v = cong (fst two)
              (cong (fst two u U.·_) (sym (presinv (snd two) v)) ∙ sym (pres· (snd two) u (U.inv v)))
              ∙ sym (multiply G _ 2 2)

    into : typ J.stage → typ C
    into = P.inr
    incl : J.stage →∙ C
    incl = into , sym (cong into (snd B.third-attaching)) ∙ sym (P.push (ptSn 11))

    abstract
      eight : (x : π' 18 C) → T.∥ Σ[ v ∈ π' 18 J.stage ]
        fst read (fst (π'∘∙Hom 17 incl) v) ≡ pos 8 ℤ[ G ]· fst read x ∥₁
      eight x = T.rec2 T.squash₁ (λ a w → T.map
        (λ { (v , t) → v , cong (fst read) t ∙ At.image a w x }) (At.M.descend a w x))
        R.bottom R.attaching

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (isInIm)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupEquiv; GroupIso→GroupEquiv; GroupIso→GroupHom; invGroupIso)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import SevenFibreHopf using (module Adj)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.JamesReading using (module M; identity; stage)
open import MarkedSixth using (sixth-stem)
open import UnstableClient using (nine-five)
open import LowClassification using (thirteen-five)
module R = ThirdStageReflection
module F = FourthStageEighteen using (X; agrees; doubled; read; realize)

G = π'Gr 18 (S₊∙ 5)
module V = M.InDegree 17

private
  module A = Adj (S₊∙ 4) 7 using (adj)
  module B = Adj (S₊∙ 4) 11
  module U = Chart 1 (π'Gr 7 (Ω (S₊∙ 5)))
    (compGroupEquiv nine-five (GroupIso→GroupEquiv (invGroupIso A.adj))) using (period)
  module W = Chart 1 (π'Gr 11 (Ω (S₊∙ 5)))
    (compGroupEquiv thirteen-five (GroupIso→GroupEquiv (invGroupIso B.adj))) using (period)
  module C = R.Read (Chart.period 1 _ (sixth-stem 3)) U.period W.period F.realize using (eight)
  a = π'∘∙Hom 17 identity

  abstract
    loops : (x : π' 18 F.X) → isInIm F.read (pos 16 ℤ[ π'Gr 17 F.X ]· x)
    loops x = T.rec T.squash₁ (λ { (v , t) → T.map
      (λ { (u , q) → u , sym (F.agrees u) ∙ q
        ∙ cong (pos 8 ℤ[ π'Gr 17 F.X ]·_) t ∙ sym (multiply (π'Gr 17 F.X) x 8 2) })
      (C.eight v) }) (F.doubled x)

    agrees : (u : π' 18 stage) → fst V.realize (fst a u) ≡ Iso.fun (fst V.adj) (fst F.read u)
    agrees = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      cong (Iso.fun (fst V.adj)) (cong ST.∣_∣₂ (sym (∘∙-assoc M.read identity g)))

abstract
  sixteen : (x : fst G) → isInIm V.realize (pos 16 ℤ[ G ]· x)
  sixteen x = T.map (λ { (u , t) → fst a u , agrees u ∙ cong (Iso.fun (fst V.adj)) t
    ∙ homPresℤ· (GroupIso→GroupHom V.adj) (Iso.inv (fst V.adj) x) (pos 16)
    ∙ cong (pos 16 ℤ[ G ]·_) (Iso.sec (fst V.adj) x) }) (loops (Iso.inv (fst V.adj) x))
