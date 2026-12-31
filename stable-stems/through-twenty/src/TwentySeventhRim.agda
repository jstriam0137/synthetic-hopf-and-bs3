{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentySeventhRim where

-- Only the eleven-dimensional axis contributes to the projected
-- fibre in degree 26, up to multiplication by four. The sixteen-
-- dimensional axis and the mixed product vanish by reducedness.

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Int.Base using (pos)

private module ReducedWhitehead where
  -- A p-divisible entry of order p has zero Whitehead product
  -- in a group without p²-torsion. A double extension argument
  -- uses only the naturality of the attaching map under degree maps.

  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.HLevels using (isPropΠ)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.HITs.Sn using (S₊; S₊∙)
  import Cubical.HITs.Join as J
  import Cubical.HITs.Pushout as P
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as S
  import Cubical.HITs.Truncation as Tr
  open import Cubical.Homotopy.Connected
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import CellObstruction using (Null; free; pointed)
  open import ThreeByThree using (Period)
  open import PrimeTransfer using (Reduced)
  import WhiteheadMultiple

  module At (l b p : ℕ) {Y : Pointed₀} (c : isConnected 3 (typ Y))
      (red : Reduced p (π'Gr (suc l + suc b) Y)) where
    module A = WhiteheadMultiple.Over l b
    module U = A.Multiple p using (module For; module L; e)
    module V = A.Multiple (p · p) using (module For; module L; e)
    X = S₊∙ (2 + l)
    B = S₊∙ (2 + b)
    G = π'Gr (suc b) Y
    D = π'Gr A.r Y

    module On (h : A.W →∙ Y) where
      left : X →∙ Y
      left = fst h ∘ P.inl , snd h
      right : B →∙ Y
      right = fst h ∘ P.inr , sym (cong (fst h) (P.push tt)) ∙ snd h

      private
        module Axis (v : B →∙ Y) where
          f : A.W →∙ Y
          fst f (P.inl x) = fst left x
          fst f (P.inr y) = fst v y
          fst f (P.push _ i) = (snd left ∙ sym (snd v)) i
          snd f = snd left
          module K = U.For f using (Extends; extend; p)
          module L = V.For f

          abstract
            extend : Period (p · p) G S.∣ v ∣₂ → K.Extends
            extend e = K.extend (red S.∣ K.p ∣₂ (sym (multiply D S.∣ K.p ∣₂ p p)
              ∙ L.read c (T.map (λ { (z , a) → (λ x _ → fst left x) , (λ _ → refl)
                  , (λ y → snd left ∙ sym (snd (v ∘∙ V.e)) ∙ funExt⁻ a (pt B) ∙ sym (funExt⁻ a y)) })
                (free (v ∘∙ V.e) (A.scale (suc b) (p · p) v V.e V.L.suspended ∙ e)))))

            vanish : Period (p · p) G S.∣ v ∣₂ →
              pos p ℤ[ G ]· S.∣ v ∣₂ ≡ S.∣ right ∣₂ → Null (fst h ∘ A.attach)
            vanish e a = T.rec2 T.squash₁ (λ { (t , l₀ , r₀) q →
                let w = λ z → t (fst z) (snd z)
                    r₁ : (y : typ B) → t (pt X) y ≡ fst right y
                    r₁ = λ y → r₀ y ∙ cong (λ (j : B →∙ Y) → fst j y) q
                in Tr.rec T.squash₁ (λ m → T.∣ w (A.toProd (P.inr tt)) , funExt (λ x →
                     sym (funExt⁻ {f = w ∘ A.prod} {g = fst h} (funExt (λ { (P.inl z) → l₀ z ; (P.inr z) → r₁ z
                        ; (P.push tt i) → m i })) (A.attach x)) ∙ cong w (A.attach-null x)) ∣₁)
                  (fst (isConnectedPathP 1 {A = λ i → t (pt X) (pt B) ≡ fst h (P.push tt i)}
                    (isConnectedPath 2 c _ _) (l₀ (pt X)) (r₁ (pt B)))) })
                (extend e) (Iso.fun (S.PathIdTrunc₀Iso {a = v ∘∙ U.e} {b = right})
                  (A.scale (suc b) p v U.e U.L.suspended ∙ a))

      abstract
        null : Period p G S.∣ right ∣₂ →
          (z : fst G) → pos p ℤ[ G ]· z ≡ S.∣ right ∣₂ → Null (fst h ∘ A.attach)
        null e = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) λ v a →
          Axis.vanish v (multiply G S.∣ v ∣₂ p p ∙ cong (pos p ℤ[ G ]·_) a ∙ e) a

private module SixthRimPair where
  -- The sphere pair in the relative James fibre covers π₂₆ after
  -- multiplication by four. Collapse S¹¹ and identify the remaining
  -- cofiber, after suspension, with Σ¹² cof(S⁵ → ΩJ₂(S⁶)).
  open import Cubical.Foundations.Prelude hiding (lift)
  open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import Cubical.Algebra.Group.Morphisms using (isInIm)
  open import RelativeMultiple using (Killed)
  open import CofibrePowers using (module Cut; along; based)
  open import SixthRimBase using (module M; d; C; high)

  open import Cubical.Foundations.Equiv using (_≃_; compEquiv; idEquiv; invEquiv; secEq)
  open import Cubical.Foundations.Isomorphism using (invIso)
  open import Cubical.Foundations.Univalence using (ua)
  open import Cubical.Data.Sigma using (fiberProjIso)
  open import Cubical.Data.Unit using (Unit; tt)
  open import Cubical.HITs.Sn using (S₊; ptSn)
  open import Cubical.HITs.Susp using (Susp; Susp^'; suspFun; congSuspEquiv)
  import Cubical.HITs.Pushout as P
  open import Cubical.Homotopy.Group.Base using (π')
  open import Cubical.Homotopy.Connected
  open import HopfInvariantOne.Geometry.CofiberCogapConnectivity using (module Cogap)
  open import StemSeven.NineRunExcision using (up; quotient)
  open import SixthRimSection using (module R; module B; j; F; Marked)
  import SphereWedgeKernel
  import DesuspendPowers as D
  import PairCofiber

  module Axes = SphereWedgeKernel.Spheres 4 9
  open Axes using () renaming (W to Pair)
  V = S₊∙ 16 →∙ F

  private
    term : {A : Type₀} → A → Unit
    term _ = tt

    abstract
      base : isConnected 12 (typ Pair)
      base = isConnectedFun→isConnected 12
        (isConnectedFunCancel (P.inr {f = λ _ → ptSn 11} {g = λ _ → ptSn 16}) (λ _ → tt) 11
          (inrConnected 11 (λ _ → ptSn 11) (λ _ → ptSn 16)
            (isConnectedPoint 11 (sphereConnected 11) _))
          (isConnected→isConnectedFun 12 (isConnectedSubtr 12 5 (sphereConnected 16))))

  module On (v : V) where
    h : Pair →∙ F
    fst h (P.inl x) = fst M.rim x
    fst h (P.inr y) = fst v y
    fst h (P.push _ i) = (snd M.rim ∙ sym (snd v)) i
    snd h = snd M.rim

    private
      t = j ∘∙ v
      X = P.cofib∙ (fst h)
      module Cog = Cogap h using (module Connectivity; cogap; quotient)

      abstract
        basic : isConnectedFun 16 (fst h)
        basic = isConnectedFunCancel P.inl (fst h) 15
          (inlConnected 15 (λ _ → ptSn 11) (λ _ → ptSn 16)
            (isConnectedFunSubtr 15 1 _ (isConnectedPoint 16 (sphereConnected 16) _)))
          M.rim-connected

        collapse : typ X ≃ P.cofib (fst t)
        collapse = PairCofiber.At.quotient (S₊∙ 11) (S₊∙ 16) (fst h)

        compare : isConnected 22 (typ X) → isConnectedFun 17 (fst h)
        compare c = isConnectedComp fst (fst Cog.cogap) 17
          (λ z → isConnectedRetractFromIso 17
            (invIso (fiberProjIso _ (λ x → fst Cog.quotient x ≡ pt X) z))
            (isConnectedPath 17 (isConnectedSubtr 18 4 c) _ _))
          (isConnectedFunSubtr 17 9 _ (Cog.Connectivity.cogap-connected 11 15 base basic))

        identify : Marked t → Susp (typ X) ≃ Susp^' 12 (typ C)
        identify m = compEquiv (congSuspEquiv collapse)
          (compEquiv (invEquiv (quotient 1 a (idEquiv _)))
            (compEquiv (P.pushoutEquiv term (suspFun a) term (up 12 (fst d))
              (idEquiv _) (idEquiv _) R.quotient refl (funExt λ x →
                cong (fst R.quotient) (funExt⁻ m x) ∙ secEq R.quotient (up 12 (fst d) x)))
              (quotient 12 (fst d) (idEquiv _))))
          where
          a : S₊ 16 → typ R.Q
          a = fst t

    abstract
      lift : Marked t → isConnectedFun 21 (fst t) → Killed 4 (π'Gr 14 C) →
        (x : π' 26 F) → isInIm (π'∘∙Hom 25 h) (pos 4 ℤ[ π'Gr 25 F ]· x)
      lift m c e = Lft.lift 4 (D.down 1 20 25 4 high-X (14 , refl)
        (along 26 4 (identify m) (D.raise 12 9 14 4 {X = C} high (3 , refl)
          (based 14 4 {X = C} (isConnectedSubtr 2 9 high) e))))
        where
        high-X : isConnected 22 (typ X)
        high-X = subst (isConnected 22) (sym (ua collapse)) (isConnectedCofib 20 {f = fst t} c)
        module Lft = Cut 25 11 16 refl h base (compare high-X)

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected using (isConnectedFun; isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Range using (module Stem)
open import StemSeven.EtaPre using (module With)
open import CellObstruction using (Null; pointed)
open import RelativeMultiple using (Killed)
open import ThreeByThree using (send; Period)
open import PrimeTransfer using (Reduced)
open import SixthRimBase using (module M; C)
open import SixthRimSection using (F; Marked; j; module Given)
open SixthRimPair using (module Axes; module On; V)
import SuspendedClasses as SC
import SixthRimProjection as Pr

module P = Pr.Column 24
open P using (A; B; w)
module W = Axes.At 25 1 3 refl refl using (module For; V; cross; i; j; left)
G = π'Gr 15 (S₊∙ 6)
E₆ = suspMapπ'Hom {A = S₊∙ 6} 15
R = π'Gr 25 F

module Assume (red : Reduced 3 A)
    (kernel : (x : fst G) → isInKer E₆ x → Period 3 G x)
    (divide : (x : fst G) → Period 3 G x → T.∥ Σ[ v ∈ fst G ] pos 3 ℤ[ G ]· v ≡ x ∥₁) where
  private
    c = isConnectedSubtr 3 4 (sphereConnected 6)
    module Mixed = ReducedWhitehead.At 9 14 3 {Y = S₊∙ 6} c red using (module On)

    module Pair (v : V) where
      h = On.h v
      u = compGroupHom (π'∘∙Hom 25 h) P.p
      m : Axes.W →∙ S₊∙ 6
      m = (fst , refl) ∘∙ h
      module K = Mixed.On m using (null; right)
      x = S.∣ K.right ∣₂

      abstract
        order : Period 3 G x
        order = kernel x (cong (fst E₆) (SC.pointed c K.right ((fst , refl) ∘∙ v) refl) ∙ sym (M.InDegree.realize-bottom 15 y)
          ∙ cong (fst (M.InDegree.realize 15))
            (M.Q.Im-fib→A⊂Ker-A→B 15 y T.∣ S.∣ v ∣₂ , refl ∣₁)
          ∙ IsGroupHom.pres1 (snd (M.InDegree.realize 15)))
          where
          y : fst G
          y = fst (M.Q.fib→A 15) S.∣ v ∣₂

        mixed : (a : π' 26 Axes.Top) → isInKer u (fst W.cross a)
        mixed = S.elim (λ _ → S.isSetPathImplicit) λ g → pointed ((fst , refl {x = pt (S₊∙ 6)}) ∘∙ (h ∘∙ (Axes.attach ∘∙ g)))
          (T.rec T.squash₁ (λ { (z , p) → T.map
            (λ { (a , t) → a , cong (_∘ fst g) t }) (K.null order z p) }) (divide x order))

        suspended : (g : S₊∙ 25 →∙ S₊∙ 15) →
          isInKer u (fst W.j (fst (fst (Stem.step 10 3)) S.∣ g ∣₂))
        suspended g = let f = With.At.by g (S₊∙ 6) in SC.pointed c _ (K.right ∘∙ Cubical.Homotopy.Group.SuspensionMap.suspMap 24 g) refl
          ∙ T.rec (S.squash₂ _ _) (λ { (z , p) → let a = sym (cong (fst f) p) ∙ homPresℤ· f z (pos 3)
             in a ∙ red (fst f z) (cong (pos 3 ℤ[ A ]·_) (sym a) ∙ send {n = 3} f x order) })
            (divide x order)

        arm : (a : π' 26 (S₊∙ 16)) → isInKer u (fst W.j a)
        arm a = cong (fst u ∘ fst W.j) (sym (secEq e a))
          ∙ S.elim {B = λ g → isInKer u (fst W.j (fst e g))}
            (λ _ → S.isSetPathImplicit) suspended (invEq e a)
          where
          e : π' 25 (S₊∙ 15) ≃ π' 26 (S₊∙ 16)
          e = fst (Stem.step 10 3)

      module U = W.For u arm mixed using (reduce)

      abstract
        reduce : (a : fst W.V) → fst u a ≡ fst w (fst W.left a)
        reduce a = U.reduce a ∙ same (fst W.left a)
          where
          same : (b : fst B) → fst u (fst W.i b) ≡ fst w b
          same = S.elim (λ _ → S.isSetPathImplicit) λ g → SC.pointed c _ _ refl

  abstract
    projected : isContr (π' 15 (S₊∙ 11)) → isContr (π' 16 (S₊∙ 11)) →
      Killed 4 (π'Gr 14 C) → (y : fst R) → isInIm w (pos 4 ℤ[ A ]· fst P.p y)
    projected low high e y = T.rec T.squash₁ (λ { (v , t) → T.map (λ { (a , r) → fst W.left a ,
        sym (Pair.reduce v a) ∙ cong (fst P.p) r ∙ homPresℤ· P.p y (pos 4) })
        (On.lift v t (Given.accurate low high (j ∘∙ v) t) e y) }) (Given.marked low high)
