{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MixedSeventeen where

module MixedExcision where
    -- Reflection in the third James cell. A fourth multiple of
    -- an anti-invariant in its kernel comes from S¹¹.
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

    module On (t : S₊∙ 11 →∙ N)
        (cn : isConnected 5 (typ N)) (cb : isConnectedFun 6 (fst b))
        (r : N →∙ N) (rt : fst r ∘ fst t ≡ fst t ∘ invSphere)
        (rb : fst r ∘ fst b ≡ fst b ∘ fst reflection) where

      module E = MixedPower.On (fst t) cn cb (fst r) rt rb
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
        p = L.fib→A 16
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

        abstract
          agrees : (x : π' 17 (S₊∙ 11)) → fst p (fst v x) ≡ fst (π'∘∙Hom 16 t) x
          agrees = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ST.∣_∣₂
            (sym (∘∙-assoc (fst , refl) gap g) ∙ cong (_∘∙ g) (ΣPathP (refl , sym (rUnit (snd t)))))

        module At (a : E.change (pt L.fib) ≡ pt L.fib) where
          action : L.fib →∙ L.fib
          action = E.change , a
          k = π'∘∙Hom 16 action
          R = π'∘∙Hom 16 r
          diff : fst K → fst K
          diff x = x K.· K.inv (fst k x)
          abstract
            square : (x : fst K) → fst p (fst k x) ≡ fst R (fst p x)
            square = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
              pointed (isConnectedSubtr 3 2 cn) _ _ refl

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

            reduce : (x : fst K) → fst j (fst k x) ≡ fst j x → fst R (fst p x) ≡ G.inv (fst p x) →
              isInIm (π'∘∙Hom 16 t) (pos 2 ℤ[ G ]· fst p x)
            reduce x e q = T.map (λ { (z , s) → z , sym (agrees z)
              ∙ cong (fst p) s ∙ pres· (snd p) x (K.inv (fst k x))
              ∙ cong (fst p x G.·_) (presinv (snd p) (fst k x)
                ∙ cong G.inv (square x ∙ q) ∙ GroupTheory.invInv G (fst p x)
                ∙ sym (G.·IdR _)) })
              (A.kernel (diff x) (pres· (snd j) x (K.inv (fst k x))
                ∙ cong (fst j x H.·_) (presinv (snd j) _ ∙ cong H.inv e) ∙ H.·InvR _))

          abstract
            more : (x : fst K) → fst R (fst p x) ≡ G.inv (fst p x) →
              isInIm (π'∘∙Hom 16 t) (pos 2 ℤ[ G ]· (pos 2 ℤ[ G ]· fst p x))
            more x q = subst (λ y → isInIm (π'∘∙Hom 16 t) (pos 2 ℤ[ G ]· y)) e
              (reduce _ (same x) (cong (fst R) e ∙ homPresℤ· R _ (pos 2)
                ∙ cong (pos 2 ℤ[ G ]·_) q ∙ cong (G.inv y G.·_) (G.·IdR _)
                ∙ sym (GroupTheory.invDistr G y y)
                ∙ cong G.inv (cong (y G.·_) (sym (G.·IdR _)) ∙ sym e)))
              where
              y : fst G
              y = fst p x
              e : fst p (pos 2 ℤ[ K ]· x) ≡ pos 2 ℤ[ G ]· y
              e = homPresℤ· p x (pos 2)

      abstract
        four : (x : π' 17 N) → fst (π'∘∙Hom 16 r) x ≡ G.inv x →
          isInKer (L.A→B 16) x → isInIm (π'∘∙Hom 16 t) (pos 2 ℤ[ G ]· (pos 2 ℤ[ G ]· x))
        four x anti h = Tr.rec T.squash₁ (λ a → T.rec T.squash₁ (λ { (u , w) →
          subst (λ y → isInIm (π'∘∙Hom 16 t) (pos 2 ℤ[ G ]· (pos 2 ℤ[ G ]· y))) w
            (At.more a u (cong (fst (π'∘∙Hom 16 r)) w ∙ anti ∙ cong G.inv (sym w))) })
          (L.Ker-A→B⊂Im-fib→A 16 x h))
          (fst (isConnectedPath 1 (isConnectedSubtr 2 10 connected) _ _))
