{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LowDescent where

-- The quaternionic Hopf sequence and the first three James stages of S⁴.

module Four where
  -- The quaternionic Hopf sequence expresses a class in π₁₂(S⁴) as a
  -- suspension from S³ plus a contribution from S⁷. The second term is
  -- zero by the stable fifth stem.
  open import Cubical.Foundations.Prelude
  open import Cubical.Functions.Embedding using (injEmbedding)
  open import Cubical.Functions.Surjection using (isEmbedding×isSurjection→isEquiv)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  import Cubical.HITs.PropositionalTruncation as PT
  open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
  open import Cubical.Algebra.Group.Base using (Group₀)
  open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; IsGroupHom; isInjective; isSurjective)
  open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
  open import StemSeven.FourthStem using (q; chart)
  import StemSeven.JamesCoordinates as Coordinates
  open import StableStems.Vanishing using (fifth-stem)

  A₃ A₄ : Group₀
  A₃ = π'Gr 10 (S₊∙ 3)
  A₄ = π'Gr 11 (S₊∙ 4)
  E₃ = suspMapπ'Hom {A = S₊∙ 3} 10

  private
    module C = Coordinates.On q chart 10 using (∂; representative; module Q)
      renaming (injective to composite-injective)

    abstract
      injective : isInjective C.∂
      injective x null = PT.rec (ST.squash₂ _ _)
        (λ { (v , p) → sym p ∙ cong (fst (C.Q.A→B 11))
          (isContr→isProp (fifth-stem 0) v (1π' 12)) ∙ IsGroupHom.pres1 (snd (C.Q.A→B 11)) })
        (C.Q.Ker-B→fib⊂Im-A→B 10 x null)

  abstract
    desuspend : (x : fst A₄) → Σ[ t ∈ fst A₃ ] (fst E₃ t ≡ x)
    desuspend x = fst (C.representative x) ,
      isInjective→isMono C.∂ injective (snd (C.representative x))

    onto : isSurjective E₃
    onto x = PT.∣ desuspend x ∣₁

    -- The boundary followed after suspension is already injective.
    faithful : isInjective E₃
    faithful x p = C.composite-injective x (cong (fst C.∂) p ∙ IsGroupHom.pres1 (snd C.∂))

  equivalence : GroupEquiv A₃ A₄
  fst equivalence = fst E₃ , isEmbedding×isSurjection→isEquiv
    (injEmbedding ST.squash₂ (isInjective→isMono E₃ faithful) , onto)
  snd equivalence = snd E₃

module ThirdStage where
  -- The James third attachment for S⁴ has relative degree ±3. Since its
  -- relative lift injects into π₁₁(J₂), no nonzero multiple of the
  -- attachment vanishes. Exactness then gives the desired surjectivity
  -- one degree higher.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Int using (ℤ; pos; abs; ·rCancel; isSetℤ)
  open import Cubical.Data.Nat.Properties using (snotz)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
  import Cubical.HITs.PropositionalTruncation as PT
  open import Cubical.Homotopy.Connected using (isConnectedFunSubtr)
  open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom)
  open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective; isSurjective)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·)
  open import HopfKernel.AttachmentKernel using (post-surjective)
  open import StableStems.Vanishing using (fourth-stem)
  import StemSeven.JamesStage as Stage
  import StemSeven.JamesReading as J
  import StemSeven.JamesFiniteNull as N
  import StemSeven.JamesFinite as F
  import StemSeven.JamesCover as C
  import StemSeven.JamesKernel as K
  import StemSeven.JamesInteger as I
  open import StemSeven.JamesCoefficient using (absolute)
  open import StemSeven.JamesLiftable using (third-lift)

  private
    module M = Stage.At 2
    module R = M.InDegree 11
    module L = C.K.LES
    open IsGroupHom

    into = π'∘∙Hom 10 C.pointed-cover
    inc = L.fib→A 10
    via = compGroupHom into inc
    id₁₁ : π' 11 (S₊∙ 11)
    id₁₁ = ∣ idfun∙ (S₊∙ 11) ∣₂

    abstract
      at-one : fst via id₁₁ ≡ K.attaching
      at-one = cong (fst inc) (cong ∣_∣₂ (∘∙-idˡ C.pointed-cover)) ∙ cong ∣_∣₂ C.project-cover

      infinite : (z : ℤ) → z ℤ[ K.A ]· K.attaching ≡ 1π' 11 → z ≡ pos 0
      infinite z p = PT.rec (isSetℤ _ _) check third-lift
        where
        check : K.Lifts → z ≡ pos 0
        check (u , q) = ·rCancel (fst I.number u) z (pos 0)
          (ℤ·≡· z (fst I.number u) ∙ sym (homPresℤ· I.number u z)
            ∙ cong (fst I.number) (K.inject (fourth-stem 2) (z ℤ[ I.G ]· u)
              (homPresℤ· K.forget u z ∙ cong (z ℤ[ K.A ]·_) q ∙ p))
            ∙ pres1 (snd I.number))
          (λ zero → snotz (sym (absolute (u , q)) ∙ cong abs zero))

      injective : isInjective inc
      injective x null = PT.rec (ST.squash₂ _ _) (λ { (v , p) →
        let (z , r) = πₙ'Sⁿ-gen-by-idfun 10 v
            zero = infinite z (cong (z ℤ[ K.A ]·_) (sym at-one)
              ∙ sym (homPresℤ· via id₁₁ z) ∙ cong (fst via) (sym r) ∙ cong (fst inc) p ∙ null)
        in sym p ∙ cong (fst into) (r ∙ cong (_ℤ[ π'Gr 10 (S₊∙ 11) ]· id₁₁) zero) ∙ pres1 (snd into) })
        (post-surjective 10 C.pointed-cover C.pointed-cover-connected x)

      include-onto : isSurjective (L.A→B 11)
      include-onto y = L.Ker-B→fib⊂Im-A→B 10 y
        (injective _ (L.Im-B→fib⊂Ker-fib→A 10 _ PT.∣ y , refl ∣₁))

    switch = π'∘∙Hom 11 J.identity
    read₃ = π'∘∙Hom 11 F.read-three
    read₂ = π'∘∙Hom 11 M.read

    abstract
      agrees : (x : π' 12 J.stage) →
        fst read₂ (fst switch x) ≡ fst read₃ (fst (L.A→B 11) x)
      agrees = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ∣_∣₂
        (sym (∘∙-assoc M.read J.identity u) ∙ cong (_∘∙ u) (sym N.read-agrees)
          ∙ ∘∙-assoc F.read-three N.include u)

      read-onto : isSurjective read₂
      read-onto x = PT.rec PT.squash₁ (λ { (v , p) → PT.map (λ { (w , q) →
        fst switch w , agrees w ∙ cong (fst read₃) q ∙ p }) (include-onto v) })
        (post-surjective 11 F.read-three (isConnectedFunSubtr 13 3 _ F.read-three-connected) x)

  abstract
    onto : isSurjective R.realize
    onto x = PT.map (λ { (v , p) → v , cong (Iso.fun (fst R.adj)) p ∙ Iso.sec (fst R.adj) x })
      (read-onto (Iso.inv (fst R.adj) x))

module Five where
  -- The only possible obstruction to desuspending a class of π₁₃(S⁵)
  -- comes from the relative 11-cell. The third James attachment reads
  -- as zero and has relative degree three, which acts as one on π₁₂(S¹¹).
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Foundations.Equiv using (_≃_; idEquiv; invEq; retEq; secEq)
  open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Sigma using (ΣPathP; _×_)
  open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
  open import Cubical.HITs.Susp using (north; south; merid)
  open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
  import Cubical.HITs.PropositionalTruncation as PT
  open import Cubical.Homotopy.Connected using (isConnectedFunSubtr)
  open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom; π'Iso)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; botᵣ)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer; isSurjective)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·ℤ)
  open import HopfKernel.AttachmentKernel using (post-surjective)
  open import StableStems.ClassicalLow using (first)
  open import StableStems.Vanishing using (fourth-stem)
  open import StemSeven.JamesExplicitThree using (degree-three)
  open import StemSeven.JamesInteger using (G; U; degree; u; axis; number; normalized; word; project)
  import StemSeven.JamesReading as J
  import StemSeven.JamesBottomCollapse as B
  import StemSeven.JamesBottomCover as Cover
  import StemSeven.Cyclic120 as Cyclic
  import StemSeven.EtaPre as Pre
  open import LowProducts using (module StableRight)

  A₄ = π'Gr 11 (S₊∙ 4)
  A₅ = π'Gr 12 (S₊∙ 5)
  E₄ : GroupHom A₄ A₅
  E₄ = suspMapπ'Hom 11

  private
    module R = J.M.InDegree 11
    F = π'Gr 11 J.Q.fib
    H = π'Gr 11 B.C
    q = B.L.A→B 11
    i = B.B.A→B 11
    out = π'∘∙Hom 11 project
    read = compGroupHom out R.realize
    module M = GroupStr (snd F)
    module N = GroupStr (snd H)
    module K = GroupStr (snd A₅)
    open IsGroupHom

    -- One degree higher than JamesBottomCollapse.zero→bottom.
    abstract
      kernel : (x : fst F) → isInKer q x → isInIm i x
      kernel x p = PT.rec PT.squash₁ (λ { (v , t) → PT.map (λ { (y , eq) → y ,
        sym (triangle y) ∙ cong (fst (B.L.fib→A 11)) eq ∙ t }) (onto v) })
        (B.L.Ker-A→B⊂Im-fib→A 11 x p)
        where
        h : GroupHom A₄ (π'Gr 11 B.L.fib)
        h = π'∘∙Hom 11 B.bottom-comparison
        onto : isSurjective h
        onto = post-surjective 11 B.bottom-comparison
          (isConnectedFunSubtr 13 1 _ B.bottom-comparison-connected)
        triangle : (y : fst A₄) → fst (B.L.fib→A 11) (fst h y) ≡ fst i y
        triangle = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
          cong ∣_∣₂ (sym (∘∙-assoc (fst , refl) B.bottom-comparison f)
            ∙ cong (_∘∙ f) (ΣPathP (refl , sym (rUnit refl))))

      on-bottom : (x : fst A₄) → fst read (fst i x) ≡ fst E₄ x
      on-bottom x = cong (fst R.realize) (triangle x) ∙ R.realize-bottom x
        where
        triangle : (y : fst A₄) → fst out (fst i y) ≡ fst (J.M.Q.A→B 11) y
        triangle = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
          cong ∣_∣₂ (sym (∘∙-assoc project J.bottom f)
            ∙ cong (_∘∙ f) (ΣPathP (refl , sym (lUnit _))))

      onto-stage : isSurjective out
      onto-stage x = PT.map (λ { (y , p) → y , triangle y ∙ cong (fst e) p ∙ secEq e x })
        (J.Q.Ker-A→B⊂Im-fib→A 11 (invEq e x) (isContr→isProp (fourth-stem 2) _ _))
        where
        change : J.stage ≃∙ J.M.stage
        change = idEquiv _ , snd J.identity
        e : π' 12 J.stage ≃ π' 12 J.M.stage
        e = fst (π'Iso 11 change)
        triangle : (y : fst F) → fst out y ≡ fst e (fst (J.Q.fib→A 11) y)
        triangle = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ∣_∣₂
          (cong (_∘∙ f) (ΣPathP (refl , lUnit (snd project)))
            ∙ ∘∙-assoc J.identity (fst , refl) f)

      triple : (v : fst G) → fst number v ≡ pos 3 → fst axis v ≡ pos 3 ℤ[ U ]· u
      triple v p = sym (retEq (fst degree) (fst axis v))
        ∙ cong (invEq (fst degree)) (p ∙ sym (rUnitℤ·ℤ (pos 3))
          ∙ cong (pos 3 ℤ[ ℤGroup ]·_) (sym normalized)
          ∙ sym (homPresℤ· (GroupEquiv→GroupHom degree) u (pos 3)))
        ∙ retEq (fst degree) (pos 3 ℤ[ U ]· u)

    module Along (a : S₊∙ 12 →∙ S₊∙ 11) where
      pre = StableRight.precompose 1 8 a
      z = ∣ Cover.spherical-cover ∘∙ a ∣₂

      abstract
        over : (v : fst G) → fst number v ≡ pos 3 → fst q (fst (pre J.Q.fib) v) ≡ z
        over v p = natural v ∙ cong (fst (pre B.C)) (triple v p)
          ∙ homPresℤ· (pre B.C) u (pos 3) ∙ cong (z N.·_) twice ∙ N.·IdR _
          where
          natural : (t : fst G) → fst q (fst (pre J.Q.fib) t) ≡ fst (pre B.C) (fst axis t)
          natural = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
            cong ∣_∣₂ (sym (∘∙-assoc B.quote-bottom f a))
          twice : pos 2 ℤ[ H ]· z ≡ N.1g
          twice = sym (homPresℤ· post ∣ a ∣₂ (pos 2))
            ∙ cong (fst post) (Cyclic.Chart.period 1 (π'Gr 11 (S₊∙ 11)) (first 8) ∣ a ∣₂)
            ∙ pres1 (snd post)
            where
            post : GroupHom (π'Gr 11 (S₊∙ 11)) H
            post = π'∘∙Hom 11 Cover.spherical-cover

        killed : (v : fst G) → isInKer word v → isInKer read (fst (pre J.Q.fib) v)
        killed v p = natural v ∙ cong (fst after) p ∙ pres1 (snd after)
          where
          after : GroupHom (π'Gr 11 (S₊∙ 5)) A₅
          after = Pre.With.At.by a (S₊∙ 5)
          adj : (S₊∙ 11 →∙ J.Q.fib) → S₊∙ 12 →∙ S₊∙ 5
          adj f = botᵣ {A = S₊∙ 4} 11 (J.M.read ∘∙ (project ∘∙ f))
          eq : (f : S₊∙ 11 →∙ J.Q.fib) (b : S₊ 13) →
            fst (botᵣ {A = S₊∙ 4} 12 (J.M.read ∘∙ (project ∘∙ (f ∘∙ a)))) b ≡
            fst (adj f ∘∙ Pre.With.straight a) b
          eq f north = refl
          eq f south = refl
          eq f (merid t j) = refl
          natural : (t : fst G) → fst read (fst (pre J.Q.fib) t) ≡ fst after (fst word t)
          natural = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ∣_∣₂
            (ΣPathP (funExt (eq f) , rUnit refl) ∙ cong (adj f ∘∙_) (Pre.With.to-normal a))

    Correct : fst H → Type₀
    Correct y = PT.∥ Σ[ x ∈ fst F ] (fst q x ≡ y) × isInKer read x ∥₁

    abstract
      correct : (y : fst H) → Correct y
      correct y = PT.rec PT.squash₁ (λ { (a , p) → subst Correct p (lifted a) })
        (post-surjective 11 Cover.spherical-cover (isConnectedFunSubtr 13 1 _ Cover.cover-connected) y)
        where
        lifted : (a : π' 12 (S₊∙ 11)) → Correct (fst (π'∘∙Hom 11 Cover.spherical-cover) a)
        lifted = ST.elim (λ _ → isProp→isSet PT.squash₁) λ a → PT.map (λ { (v , p , t) →
          fst (Along.pre a J.Q.fib) v , Along.over a v p , Along.killed a v t }) degree-three

      reduce : (x : fst F) → isInIm E₄ (fst read x)
      reduce x = PT.rec PT.squash₁ (λ { (v , p , t) → PT.map (λ { (y , h) →
        y , sym (on-bottom y) ∙ cong (fst read) h ∙ pres· (snd read) x (M.inv v)
          ∙ cong (fst read x K.·_) (presinv (snd read) v ∙ cong K.inv t ∙ GroupTheory.inv1g A₅)
          ∙ K.·IdR _ })
        (kernel (x M.· M.inv v) (pres· (snd q) x _ ∙ cong (fst q x N.·_)
          (presinv (snd q) v ∙ cong N.inv p) ∙ N.·InvR _)) }) (correct (fst q x))

  abstract
    onto : isSurjective E₄
    onto z = PT.rec PT.squash₁ (λ { (u , p) → PT.rec PT.squash₁
      (λ { (x , t) → PT.map (λ { (y , r) → y , r ∙ cong (fst R.realize) t ∙ p }) (reduce x) })
      (onto-stage u) }) (ThirdStage.onto z)
