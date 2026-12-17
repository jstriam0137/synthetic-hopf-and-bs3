{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MixedJames where

private
  module MixedExcision where
    -- One dimension beyond the usual surjective Blakers–Massey range,
    -- a doubled anti-invariant belongs to the spherical attaching image.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
    open import Cubical.Foundations.Equiv using (fiber)
    open import Cubical.Foundations.Isomorphism using (Iso; isoToIsEquiv)
    open import Cubical.Foundations.GroupoidLaws using (rUnit)
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Unit using (Unit; tt)
    open import Cubical.Data.Sigma using (ΣPathP; _×_)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected; invSphere)
    open import Cubical.HITs.Susp using (Susp∙; toSuspPointed)
    import Cubical.HITs.Pushout as P
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.Truncation as Tr
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
    open import Cubical.Homotopy.Group.Base
    open import Cubical.Homotopy.Group.LES using (module π'LES)
    open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
    import Cubical.Algebra.Group.MorphismProperties
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
    open import GridSphereReflection using (reflection)
    open import HopfKernel.AttachmentKernel using (post-injective)
    open import SuspendedClasses using (pointed)
    import MixedCone
    import FibreConeExcision as Excision

    module On (N : Pointed₀) (t : S₊∙ 11 →∙ N) (b : S₊∙ 4 →∙ N)
        (cn : isConnected 5 (typ N)) (cb : isConnectedFun 6 (fst b))
        (r : N →∙ N) (rt : fst r ∘ fst t ≡ fst t ∘ invSphere)
        (rb : fst r ∘ fst b ≡ fst b ∘ fst reflection) where

      module E = MixedCone.On (fst t) (fst b) cn cb (fst r) rt rb
      include : N →∙ E.C
      include = E.p , sym (cong E.p (snd t)) ∙ sym (P.push (ptSn 11))
      module L = π'LES include
      gap : S₊∙ 11 →∙ L.fib
      gap = E.lift , ΣPathP (snd t , compPath-filler'
        (sym (cong E.p (snd t))) (sym (P.push (ptSn 11))))

      private
        open IsGroupHom
        ct : isConnectedFun 4 (fst t)
        ct = isConnectedFunCancel' _ (λ _ → tt) 4 (isConnected→isConnectedFun 5 cn)
          (isConnected→isConnectedFun 4 (isConnectedSubtr 4 8 (sphereConnected 11)))
        module BM = BlakersMassey□ (λ _ → tt) (fst t) 11 3
          (isConnected→isConnectedFun _ (sphereConnected 11)) ct

        reverse : Iso (Σ (Unit × typ N) BM.PushoutPath×) E.K
        Iso.fun reverse ((tt , x) , p) = x , sym p
        Iso.inv reverse (x , p) = (tt , x) , sym p
        Iso.sec reverse _ = refl
        Iso.ret reverse _ = refl

        abstract
          enough : isConnectedFun 14 (fst gap)
          enough = isConnectedComp _ _ 14 (isEquiv→isConnected _ (isoToIsEquiv reverse) _)
            BM.isConnected-toPullback

          connected : isConnected 12 E.K
          connected = inrConnected 12 (λ _ → tt) (fst t)
            (isConnected→isConnectedFun 12 (sphereConnected 11)) E.o

        module A = Excision.Attachment 13 11 4 refl (sphereConnected 11) gap (isConnectedFunSubtr 5 9 _ enough)
        U = A.Y
        Z = Tr.hLevelTrunc∙ 17 (Susp∙ (typ U))
        τ : Susp∙ (typ U) →∙ Z
        τ = Tr.∣_∣ₕ , refl
        detector = Ω→ τ ∘∙ toSuspPointed U
        f = detector ∘∙ A.j
        d = π'∘∙Hom 13 detector
        v = π'∘∙Hom 13 gap
        j = π'∘∙Hom 13 A.j
        p = L.fib→A 13
        K = π'Gr 13 L.fib
        G = π'Gr 13 N
        module K = GroupStr (snd K)
        module G = GroupStr (snd G)
        module H = GroupStr (snd (π'Gr 13 U))

        abstract
          faithful : isConnectedFun 16 (fst detector)
          faithful = isConnectedComp _ _ 16
            (isConnectedΩ→ 16 τ (elim.isConnectedPrecompose (fst τ) 17
              (λ P → Tr.elim (λ x → P x .snd) , λ _ → refl)))
            (isConnectedFunSubtr 16 12 _ (isConnectedσ 13 {A = U}
              (isConnectedCofib 13 {f = fst gap} enough)))

          vanish : (x : S₊ 11) → fst f (fst gap x) ≡ refl
          vanish x = cong (fst detector) (sym (P.push x)) ∙ snd detector

        module Mix = E.At.Out (snd (include ∘∙ b)) Z
          (Tr.isOfHLevelTrunc 17 _ _) (fst f) vanish

        abstract
          agrees : (x : π' 14 (S₊∙ 11)) → fst p (fst v x) ≡ fst (π'∘∙Hom 13 t) x
          agrees = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ST.∣_∣₂
            (sym (∘∙-assoc (fst , refl) gap g) ∙ cong (_∘∙ g) (ΣPathP (refl , sym (rUnit (snd t)))))

        module At (a : E.change (pt L.fib) ≡ pt L.fib) where
          action : L.fib →∙ L.fib
          action = E.change , a
          k = π'∘∙Hom 13 action
          R = π'∘∙Hom 13 r
          diff : fst K → fst K
          diff x = x K.· K.inv (fst k x)
          abstract
            square : (x : fst K) → fst p (fst k x) ≡ fst R (fst p x)
            square = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
              pointed (isConnectedSubtr 3 2 cn) _ _ refl

            same : (x : fst K) → fst j (fst k x) ≡ fst j x
            same = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
              Cubical.Algebra.Group.MorphismProperties.isInjective→isMono d (post-injective 13 detector faithful)
                {x = fst j (fst k ST.∣ u ∣₂)} {y = fst j ST.∣ u ∣₂}
                (T.rec (ST.squash₂ _ _) (λ eq → cong ST.∣_∣₂
                  (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ s → eq (fst u s)))) Mix.agrees)

            reduce : (x : fst K) → fst R (fst p x) ≡ G.inv (fst p x) →
              isInIm (π'∘∙Hom 13 t) (pos 2 ℤ[ G ]· fst p x)
            reduce x q = T.map (λ { (z , s) → z , sym (agrees z)
              ∙ cong (fst p) s ∙ pres· (snd p) x (K.inv (fst k x))
              ∙ cong (fst p x G.·_) (presinv (snd p) (fst k x)
                ∙ cong G.inv (square x ∙ q) ∙ GroupTheory.invInv G (fst p x)
                ∙ sym (G.·IdR _)) })
              (A.kernel (diff x) (pres· (snd j) x (K.inv (fst k x))
                ∙ cong (fst j x H.·_) (presinv (snd j) _ ∙ cong H.inv (same x)) ∙ H.·InvR _))

      abstract
        doubled : (x : π' 14 N) → fst (π'∘∙Hom 13 r) x ≡ G.inv x →
          isInKer (L.A→B 13) x → isInIm (π'∘∙Hom 13 t) (pos 2 ℤ[ G ]· x)
        doubled x anti h = Tr.rec T.squash₁ (λ a → T.rec T.squash₁ (λ { (u , w) →
          subst (λ y → isInIm (π'∘∙Hom 13 t) (pos 2 ℤ[ G ]· y)) w
            (At.reduce a u (cong (fst (π'∘∙Hom 13 r)) w ∙ anti ∙ cong G.inv (sym w))) })
          (L.Ker-A→B⊂Im-fib→A 13 x h))
          (fst (isConnectedPath 1 (isConnectedSubtr 2 10 connected) _ _))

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
      module A = N.Action S.e
      module Two = B.Two
      module Stage = Two.Stage
      c = Two.C≃J₂
      t = B.third-boundary

    reverse : typ J.stage → typ J.stage
    reverse = invEq c ∘ A.R ∘ fst c

    private
      abstract
        coordinate : (x : S₊ 4) → fst c (P.inr x) ≡ A.V.bottom x
        coordinate x =
          cong (invEq Stage.𝕁₂≃P[X×X←X⋁X→X] ∘ fst Two.M≃J₂push) (retEq Two.M≃C (P.inr x))
          ∙ retEq Stage.𝕁₂≃P[X×X←X⋁X→X] (A.V.bottom x)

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

-- For a suspended class in the second James stage, the mixed part
-- of the third attaching kernel can be removed after doubling.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected; invSphere)
open import Cubical.HITs.Susp using (north; south; merid; suspFun∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import GridSphereReflection using (reflection)
open import RimInjection using (b; enter)
open import QuaternionicImage using (D; G; E₃; E₄)
open import SuspendedClasses using (pointed; normalize)
import Cubical.Foundations.HLevels
import Cubical.Data.Unit
import Cubical.HITs.Wedge
import Cubical.HITs.Sn.Multiplication
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
import StemSeven.JamesReading as J
import StemSeven.JamesBoundary as B
private module R = JamesThirdReflection
import JamesConeExtension as C

A = π'Gr 13 J.stage
attach = π'∘∙Hom 13 B.third-attaching
written : fst D → fst A
written x = fst enter (fst E₃ x)

s = π'∘∙Hom 13 J.read-word
module V = J.M.InDegree 13

private
  open IsGroupHom
  module A = GroupStr (snd A)
  abstract
    connected : isConnected 5 (typ J.stage)
    connected = connectedFunPresConnected 5 {f = fst J.read-word}
      (isConnectedPath 5 (sphereConnected 5) _ _)
      (isConnectedFunSubtr 5 7 _ J.M.read-connected)

    low : isConnectedFun 6 (fst b)
    low = isConnectedFunSubtr 6 2 _ (inrConnected 8 (λ _ → Cubical.Data.Unit.tt)
      (Cubical.HITs.Wedge.fold⋁ ∘ J.J₂.W) (isConnected→isConnectedFun _
        (isConnectedRetractFromIso 8 (Cubical.HITs.Sn.Multiplication.IsoSphereJoin 3 3)
          (sphereConnected 7))))

abstract
  read : (x : fst G) → Iso.fun (fst V.adj) (fst s (fst enter x)) ≡ fst E₄ x
  read x = cong (Iso.fun (fst V.adj)) (eq x) ∙ V.realize-bottom x
    where
    eq : (y : fst G) → fst s (fst enter y) ≡
      fst (π'∘∙Hom 13 J.M.read) (fst (J.M.Q.A→B 13) y)
    eq = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      pointed (isConnectedSubtr 3 2 (isConnectedPath 5 (sphereConnected 5) _ _)) _ _ refl

private
  abstract
    zero : (x : fst G) → isInKer E₄ x → isInKer s (fst enter x)
    zero x h = isoFunInjective (fst V.adj) _ _ (read x ∙ h ∙ sym (pres1 (snd V.adj)))

  module At (a : R.reverse ∘ fst b ≡ fst b ∘ fst reflection)
    (w : R.reverse ∘ fst B.third-attaching ≡ fst B.third-attaching ∘ invSphere) where
    r : J.stage →∙ J.stage
    r = R.reverse , funExt⁻ a (ptSn 4)
    module M = MixedExcision.On J.stage B.third-attaching b connected low r w a
    z = π'∘∙Hom 13 r

    abstract
      anti : (x : fst D) → fst z (written x) ≡ A.inv (written x)
      anti = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        let y = ST.∣ suspFun∙ (fst u) ∣₂
            e = cong (fst enter) (cong ST.∣_∣₂ (normalize 12 u))
        in cong (fst z) (sym e)
          ∙ pointed (isConnectedSubtr 3 2 connected) _ _
            (cong (_∘ fst (suspFun∙ (fst u))) a ∙ funExt λ
              { north → refl ; south → refl ; (merid x i) →
                cong (fst b) (λ j → (cong-∙ (fst (suspFun∙ (fst u))) (merid x)
                    (sym (merid (ptSn 13))) ∙ cong (λ z → merid (fst u x) ∙ sym (merid z)) (snd u))
                    (~ j) (~ i)) })
          ∙ presinv (snd enter) y ∙ cong A.inv e

      killed : (x : fst A) → isInKer (π'∘∙Hom 13 C.include) x → isInKer (M.L.A→B 13) x
      killed = ST.elim (λ _ → isProp→isSet
        (Cubical.Foundations.HLevels.isPropΠ λ _ → ST.squash₂ _ _))
        λ u h → T.rec (ST.squash₂ _ _) (λ p → cong ST.∣_∣₂
          (JamesBased (M.include ∘∙ u) (pt C.cone) (cong fst p)))
          (Iso.fun ST.PathIdTrunc₀Iso h)
        where
        JamesBased : {X Y : Pointed₀} (f : X →∙ Y) (y : typ Y) →
          (fst f ≡ (λ _ → y)) → f ≡ const∙ X Y
        JamesBased {X} {Y} (g , p) y h = Cubical.Foundations.Prelude.J
          (λ u _ → (q : u (pt X) ≡ pt Y) → (u , q) ≡ const∙ X Y)
          (λ q i → (λ _ → q i) , λ j → q (i ∨ j)) (sym h) p

abstract
  doubled : (x : fst D) → isInKer E₄ (fst E₃ x) →
    isInIm attach (pos 2 ℤ[ A ]· written x)
  doubled x p = T.rec2 T.squash₁ (λ a w → At.M.doubled a w (written x) (At.anti a w x)
    (At.killed a w (written x) (C.kernel _ (zero _ p)))) R.bottom R.attaching
