{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MixedBoundaryAction where

module MixedExcision where
    -- Reflection on the mixed term of the relative boundary.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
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
    open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom; isInIm; isInKer)
    import Cubical.Algebra.Group.MorphismProperties
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
    open import GridSphereReflection using (reflection)
    open import HopfKernel.AttachmentKernel using (post-injective)
    open import SuspendedClasses using (pointed)
    import MixedPower
    import StemSeven.JamesReading as J
    b : S₊∙ 4 →∙ J.stage
    b = P.inr , refl
    open import Cubical.Foundations.Path using (compPathr-cancel)
    open import Cubical.Foundations.GroupoidLaws using (lUnit)
    open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
    open import BoundaryLift using (pinchMultiple-class)
    import FreeScalar

    N = J.stage
    import FibreConeExcision as Excision

    import AdjointBoundaryAction as BA
    open import Cubical.Foundations.GroupoidLaws using (cong-∙; cong-∙∙)
    open import Cubical.HITs.Susp using (toSusp)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
    module On (six : (x : π' 17 (S₊∙ 11)) → pos 2 ℤ[ π'Gr 16 (S₊∙ 11) ]· x ≡ 1π' 17) (t : S₊∙ 11 →∙ N)
        (cn : isConnected 5 (typ N)) (cb : isConnectedFun 6 (fst b))
        (r : N →∙ N) (rt : fst r ∘ fst t ≡ fst t ∘ invSphere)
        (rb : fst r ∘ fst b ≡ fst b ∘ fst reflection) where

      module E = MixedPower.On (fst t) cn cb (fst r) rt rb
      include : N →∙ E.C
      include = E.p , sym (cong E.p (snd t)) ∙ sym (P.push (ptSn 11))
      module L = π'LES include
      module B = BA.On 16 include
      module W = GroupStr (snd B.H)
      turn : E.C →∙ E.C
      turn = E.e , refl
      actionC = π'∘∙Hom 17 turn
      difference : fst B.H → fst B.H
      difference x = x W.· W.inv (fst actionC x)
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

        module A = Excision.Attachment 16 11 7 refl (sphereConnected 11) gap (isConnectedFunSubtr 8 6 _ enough)
        U = A.Y
        Z = Tr.hLevelTrunc∙ 20 (Susp∙ (typ U))
        τ : Susp∙ (typ U) →∙ Z
        τ = Tr.∣_∣ₕ , refl
        detector = Ω→ τ ∘∙ toSuspPointed U
        f = detector ∘∙ A.j
        d = π'∘∙Hom 16 detector
        v = π'∘∙Hom 16 gap
        j = π'∘∙Hom 16 A.j
        K = π'Gr 16 L.fib
        G = π'Gr 16 N
        module K = GroupStr (snd K)
        module G = GroupStr (snd G)
        module H = GroupStr (snd (π'Gr 16 U))

        abstract
          faithful : isConnectedFun 19 (fst detector)
          faithful = isConnectedComp _ _ 19
            (isConnectedΩ→ 19 τ (elim.isConnectedPrecompose (fst τ) 20
              (λ P → Tr.elim (λ x → P x .snd) , λ _ → refl)))
            (isConnectedFunSubtr 19 9 _ (isConnectedσ 13 {A = U}
              (isConnectedCofib 13 {f = fst gap} enough)))

          vanish : (x : S₊ 11) → fst f (fst gap x) ≡ refl
          vanish x = cong (fst detector) (sym (P.push x)) ∙ snd detector

        module Mix = E.At.Out (snd (include ∘∙ b)) Z
          (Tr.isOfHLevelTrunc 20 _ _) (fst f) vanish

        module At (a : E.change (pt L.fib) ≡ pt L.fib) where
          action : L.fib →∙ L.fib
          action = E.change , a
          k = π'∘∙Hom 16 action
          abstract
            same : (x : fst K) → fst j (fst k (pos 2 ℤ[ K ]· x)) ≡ fst j (pos 2 ℤ[ K ]· x)
            same = ST.elim (λ _ → ST.isSetPathImplicit) λ u → transportGoal u
              where
              transportGoal : (u : S₊∙ 17 →∙ L.fib) →
                fst j (fst k (pos 2 ℤ[ K ]· ST.∣ u ∣₂)) ≡ fst j (pos 2 ℤ[ K ]· ST.∣ u ∣₂)
              transportGoal u = subst (λ y → fst j (fst k y) ≡ fst j y) (sym twice)
                (Cubical.Algebra.Group.MorphismProperties.isInjective→isMono d (post-injective 16 detector faithful)
                  {x = fst j (fst k pinched)} {y = fst j pinched}
                  (T.rec (ST.squash₂ _ _) (λ eq → cong ST.∣_∣₂
                    (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ s →
                      sym (compPathr-cancel (fst f (fst u (FreeScalar.pinch 16 2 s))) _)
                      ∙ cong (_∙ fst f (fst u (FreeScalar.pinch 16 2 s)))
                        (FreeScalar.compose 16 2 Z (Mix.h ∘ fst u , base) s ∙ eq (fst u s))
                      ∙ sym (lUnit _)))) Mix.agrees))
                where
                base : Mix.h (fst u (ptSn 17)) ≡ refl
                base = cong Mix.h (snd u) ∙ cong₂ _∙_ (cong (fst f) a ∙ snd f)
                  (cong sym (snd f)) ∙ sym (rUnit refl)
                pinched : fst K
                pinched = fst (π'∘∙Hom 16 u) ST.∣ BoundaryLift.pinchMultiple 2 (id∙ (S₊∙ 17)) ∣₂
                twice : pos 2 ℤ[ K ]· ST.∣ u ∣₂ ≡ pinched
                twice = cong (pos 2 ℤ[ K ]·_) (cong ST.∣_∣₂ (sym (∘∙-idˡ u)))
                  ∙ sym (homPresℤ· (π'∘∙Hom 16 u) ST.∣ id∙ (S₊∙ 17) ∣₂ (pos 2))
                  ∙ cong (fst (π'∘∙Hom 16 u)) (pinchMultiple-class 16 2 (id∙ (S₊∙ 17)))
            boundary : (x : fst B.H) → fst k (fst B.δ x) ≡ fst B.δ (fst actionC x)
            boundary = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
              pointed (isConnectedSubtr 3 9 connected) _ _
                (funExt λ x → change (fst (B.A.down u) x) ∙ cong (fst B.r) (down u x))
              where
              change : (q : typ (Ω E.C)) → E.change (fst B.r q) ≡ fst B.r (cong E.e q)
              change q = cong (fst r (pt N) ,_) (cong-∙ E.e (snd include) (sym q))
                ∙ cong (λ z → B.act z (cong E.e q)) a
              down : (u : S₊∙ 18 →∙ E.C) (x : S₊ 17) →
                cong E.e (fst (B.A.down u) x) ≡ fst (B.A.down (turn ∘∙ u)) x
              down u x = cong-∙∙ E.e (sym (snd u)) (cong (fst u) (toSusp (S₊∙ 17) x)) (snd u)
                ∙ cong (λ z → sym z ∙∙ cong (E.e ∘ fst u) (toSusp (S₊∙ 17) x) ∙∙ z)
                  (rUnit (cong E.e (snd u)))

            fixed : (x : fst B.H) → fst j (fst B.δ (fst actionC (pos 2 ℤ[ B.H ]· x))) ≡
              fst j (fst B.δ (pos 2 ℤ[ B.H ]· x))
            fixed x = cong (fst j) (sym (boundary _))
              ∙ cong (fst j ∘ fst k) h ∙ same (fst B.δ x) ∙ cong (fst j) (sym h)
              where
              h : fst B.δ (pos 2 ℤ[ B.H ]· x) ≡ pos 2 ℤ[ K ]· fst B.δ x
              h = homPresℤ· B.δ x (pos 2)

            twice : (x : fst K) → isInKer j x → pos 2 ℤ[ K ]· x ≡ K.1g
            twice x q = T.rec (ST.squash₂ _ _) (λ { (z , l) → cong (pos 2 ℤ[ K ]·_) (sym l)
              ∙ sym (homPresℤ· v z (pos 2)) ∙ cong (fst v) (six z)
              ∙ pres1 (snd v) }) (A.kernel x q)

            descend : (x : fst B.H) → isInIm B.enter (pos 2 ℤ[ B.H ]· difference (pos 2 ℤ[ B.H ]· x))
            descend x = BA.exact 16 include cc (isConnectedFunSubtr 3 9 _ cp)
              _ (homPresℤ· B.δ _ (pos 2) ∙ twice _ (pres· (snd read) y _
                ∙ cong (fst read y H.·_) (presinv (snd read) _ ∙ cong H.inv (fixed x)) ∙ H.·InvR _))
              where
              cp : isConnectedFun 12 (fst include)
              cp = inrConnected 12 (λ _ → tt) (fst t) (isConnected→isConnectedFun 12 (sphereConnected 11))
              cc : isConnected 3 (typ E.C)
              cc = isConnectedFun→isConnected 3 (isConnectedFunCancel (fst include) (λ _ → tt) 2
                (isConnectedFunSubtr 2 10 _ cp) (isConnected→isConnectedFun 3 (isConnectedSubtr 3 2 cn)))
              y : fst B.H
              y = pos 2 ℤ[ B.H ]· x
              read : GroupHom B.H (π'Gr 16 U)
              read = compGroupHom B.δ j

      abstract
        descend : (x : fst B.H) → isInIm B.enter (pos 2 ℤ[ B.H ]· difference (pos 2 ℤ[ B.H ]· x))
        descend x = Tr.rec T.squash₁ (λ a → At.descend a x)
          (fst (isConnectedPath 1 (isConnectedSubtr 2 10 connected) _ _))
