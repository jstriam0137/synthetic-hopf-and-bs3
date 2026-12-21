{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourthReflection where

-- For a suspended class killed by three, the kernel of E₄
-- is already visible at the second James stage.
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

-- The reflection acts by inversion on a suspension.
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
open import MixedSeventeen using (module MixedExcision)
open MixedExcision using (b)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import SuspendedClasses using (pointed; normalize)
import Cubical.Foundations.HLevels
import Cubical.Data.Unit
import Cubical.HITs.Wedge
import Cubical.HITs.Sn.Multiplication
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
import StemSeven.JamesReading as J
import StemSeven.JamesBoundary as B
private module R = JamesThirdReflection
import StemSeven.JamesFiniteNull as N
import StemSeven.JamesFinite as F
import CellObstruction
import FourthGap
open import TwelfthFiniteJames using (retract)
open import ThreeByThree using (send; Period)
open import MarkedSixth using (sixth-stem)
open import StemSeven.Cyclic120 using (module Chart)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·; rUnitℤ·)
open import Cubical.Foundations.Univalence using (hPropExt)

D = π'Gr 15 (S₊∙ 3)
G = π'Gr 16 (S₊∙ 4)
E₃ = suspMapπ'Hom {A = S₊∙ 3} 15
E₄ = suspMapπ'Hom {A = S₊∙ 4} 16
enter = π'∘∙Hom 16 b
i = π'∘∙Hom 16 N.include

A = π'Gr 16 J.stage
attach = π'∘∙Hom 16 B.third-attaching
written : fst D → fst A
written x = fst enter (fst E₃ x)

s = π'∘∙Hom 16 J.read-word
module V = J.M.InDegree 16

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
      fst (π'∘∙Hom 16 J.M.read) (fst (J.M.Q.A→B 16) y)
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
    module M = MixedExcision.On B.third-attaching connected low r w a
    z = π'∘∙Hom 16 r

    abstract
      anti : (x : fst D) → fst z (written x) ≡ A.inv (written x)
      anti = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        let y = ST.∣ suspFun∙ (fst u) ∣₂
            e = cong (fst enter) (cong ST.∣_∣₂ (normalize 15 u))
        in cong (fst z) (sym e)
          ∙ pointed (isConnectedSubtr 3 2 connected) _ _
            (cong (_∘ fst (suspFun∙ (fst u))) a ∙ funExt λ
              { north → refl ; south → refl ; (merid x i) →
                cong (fst b) (λ j → (cong-∙ (fst (suspFun∙ (fst u))) (merid x)
                    (sym (merid (ptSn 16))) ∙ cong (λ z → merid (fst u x) ∙ sym (merid z)) (snd u))
                    (~ j) (~ i)) })
          ∙ presinv (snd enter) y ∙ cong A.inv e

      killed : (x : fst A) → isInKer i x → isInKer (M.L.A→B 16) x
      killed = ST.elim (λ _ → isProp→isSet (Cubical.Foundations.HLevels.isPropΠ λ _ → ST.squash₂ _ _))
        λ u q → CellObstruction.pointed (M.include ∘∙ u) (T.rec T.squash₁ (λ { (r₀ , e) →
          T.map (λ { (z₀ , p) → r₀ z₀ , funExt λ s₀ → sym (e (fst u s₀)) ∙ cong r₀ (funExt⁻ p s₀) })
            (CellObstruction.free (N.include ∘∙ u) q) }) retract)

  abstract
    cancel : (X : Group₀) (x : fst X) → Period 3 X x → Period 2 X x → x ≡ GroupStr.1g (snd X)
    cancel X x q p = sym (U.·IdR x) ∙ cong (x U.·_) (sym p) ∙ q
      where module U = GroupStr (snd X)

    agrees : (x : fst A) → fst (π'∘∙Hom 16 F.read-three) (fst i x) ≡ fst s x
    agrees = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ST.∣_∣₂
      (sym (∘∙-assoc F.read-three N.include u) ∙ cong (_∘∙ u) N.read-agrees)

    descend : (x : fst A) → Period 3 A x → isInKer s x → isInKer i x
    descend x e q = cancel (π'Gr 16 F.three) _ (send {n = 3} i x e)
      (FourthGap.two _ (agrees x ∙ q))

    strip : (x : fst A) → Period 3 A x → Period 2 A (pos 2 ℤ[ A ]· x) → Period 2 A x
    strip x q = cancel A _ (three)
      where
      open import StemThree.TwoPrimaryReadout using (multiply)
      three : Period 3 A (pos 2 ℤ[ A ]· x)
      three = sym (multiply A x 3 2) ∙ multiply A x 2 3 ∙ cong (pos 2 ℤ[ A ]·_) q ∙ rUnitℤ· A (pos 2)

abstract
  reflect : (x : fst D) → Period 3 A (written x) → isInKer E₄ (fst E₃ x) → written x ≡ 1π' 17
  reflect x e q = T.rec2 (A.is-set _ _) (λ a w → T.rec (A.is-set _ _) (λ { (v , t) →
    cancel A _ e (strip _ e (strip _ (sym (multiply A (written x) 3 2) ∙ multiply A (written x) 2 3
      ∙ cong (pos 2 ℤ[ A ]·_) e ∙ rUnitℤ· A (pos 2))
      (cong (pos 2 ℤ[ A ]·_) (sym t) ∙ send {n = 2} attach v (Chart.period 1 _ (sixth-stem 3) v)))) })
      (At.M.four a w _ (At.anti a w x) (At.killed a w _ (descend _ e (zero _ q))))) R.bottom R.attaching
    where open import StemThree.TwoPrimaryReadout using (multiply)
