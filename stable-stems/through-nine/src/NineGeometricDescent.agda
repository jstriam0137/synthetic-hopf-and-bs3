{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineGeometricDescent where

-- The third James attaching map has relative degree ±3. On both
-- π₁₂(S¹¹) and π₁₃(S¹¹) this acts as the identity. First, this lets
-- the second stage realize every class. Then we can remove the
-- remaining obstruction to lifting each class from the bottom cell.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv using (_≃_; idEquiv; invEq; retEq; secEq)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit)
open import Cubical.Data.Int using (ℤ; pos; negsuc; abs)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP; _×_)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp using (north; south; merid)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected using (isConnectedFunSubtr)
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom; π'Iso)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; botᵣ)
open import Cubical.Algebra.Group.Base using (Group; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; IsGroupHom; GroupHom; isInIm; isInKer; isInjective; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·-negsuc; rUnitℤ·ℤ)
open import HopfKernel.AttachmentKernel using (post-surjective; post-injective)

open import StemSeven.JamesInteger using (G; U; degree; u; axis; number; normalized; word; project)
import StemSeven.JamesReading as J
import StemSeven.JamesBottomCollapse as B
import StemSeven.JamesBottomCover as Cover

import StemSeven.EtaPre as Pre
open import Cubical.Homotopy.Connected using (isConnectedFun; isConnectedSuc→isSurjection)
open import Cubical.Homotopy.Group.SuspensionMap using (isConnectedSuspMap)
open import Cubical.Algebra.Group.MorphismProperties using (isPropIsGroupHom)

import StemSeven.JamesFiniteNull as N
import StemSeven.JamesFinite as F
import NineGeometricCover as C
import StemSeven.JamesKernel as K

open import StableStems.ClassicalLow using (first)
open import StableStems.Vanishing using (fifth-stem)
open import StableSecond using (second-stem)
open import StemSeven.JamesExplicitThree using (degree-three)
import StemSeven.Cyclic120 as Cyclic
open import StemSeven.JamesCoefficient using (absolute)
open import StemSeven.JamesLiftable using (third-lift)

private
  open IsGroupHom
  module Triple (V : Group ℓ-zero) (x : fst V)
    (twice : pos 2 ℤ[ V ]· x ≡ GroupStr.1g (snd V)) where
    module M = GroupStr (snd V)

    positive : (n : ℕ) → n ≡ 3 → pos n ℤ[ V ]· x ≡ x
    positive n p = cong (λ j → pos j ℤ[ V ]· x) p ∙ cong (x M.·_) twice ∙ M.·IdR _

    action : (z : ℤ) → abs z ≡ 3 → z ℤ[ V ]· x ≡ x
    action (pos n) p = positive n p
    action (negsuc n) p = ℤ·-negsuc V n x ∙ cong M.inv (positive (suc n) p)
      ∙ sym (GroupTheory.invUniqueL V (cong (x M.·_) (sym (M.·IdR x)) ∙ twice))

  module Basis (V : Group ℓ-zero) (e : GroupEquiv V ℤGroup)
    (b : fst V) (norm : fst (fst e) b ≡ pos 1) where
    abstract
      coordinate : (v : fst V) → v ≡ fst (fst e) v ℤ[ V ]· b
      coordinate v = sym (retEq (fst e) v)
        ∙ cong (invEq (fst e)) (sym (rUnitℤ·ℤ z)
          ∙ cong (z ℤ[ ℤGroup ]·_) (sym norm)
          ∙ sym (homPresℤ· (GroupEquiv→GroupHom e) b z))
        ∙ retEq (fst e) (z ℤ[ V ]· b)
        where
        z : ℤ
        z = fst (fst e) v

  coordinate : (v : fst G) → fst axis v ≡ fst number v ℤ[ U ]· u
  coordinate v = Basis.coordinate U degree u normalized (fst axis v)

  -- In this range the right factor desuspends, so precomposition
  -- defines a homomorphism in the left factor as well.
  module Right (m : ℕ) (h : isConnectedFun 1 (suspMap {A = S₊∙ 10} m))
    (a : S₊∙ (suc (suc m)) →∙ S₊∙ 11) (A : Pointed₀) where
    pre : GroupHom (π'Gr 10 A) (π'Gr (suc m) A)
    fst pre = ST.map (_∘∙ a)
    snd pre = PT.rec (isPropIsGroupHom (π'Gr 10 A) (π'Gr (suc m) A) {f = ST.map (_∘∙ a)})
      (λ { (v , p) → subst additive p (snd (Pre.With.At.by v A)) })
      (isConnectedSuc→isSurjection {n = 0} h a)
      where
      additive : (S₊∙ (suc (suc m)) →∙ S₊∙ 11) → Type₀
      additive w = IsGroupHom (snd (π'Gr 10 A)) (ST.map (_∘∙ w)) (snd (π'Gr (suc m) A))

  module Detect {n : ℕ} (a : S₊∙ (suc n) →∙ S₊∙ 11)
    (pre : (A : Pointed₀) → GroupHom (π'Gr 10 A) (π'Gr n A))
    (law : (A : Pointed₀) (f : S₊∙ 11 →∙ A) → fst (pre A) ∣ f ∣₂ ≡ ∣ f ∘∙ a ∣₂)
    (period : pos 2 ℤ[ π'Gr n (S₊∙ 11) ]· ∣ a ∣₂ ≡ 1π' (suc n)) where
    H = π'Gr n B.C
    q = B.L.A→B n
    post : GroupHom (π'Gr n (S₊∙ 11)) H
    post = π'∘∙Hom n Cover.spherical-cover
    z = fst post ∣ a ∣₂

    abstract
      twice : pos 2 ℤ[ H ]· z ≡ 1π' (suc n)
      twice = sym (homPresℤ· post ∣ a ∣₂ (pos 2)) ∙ cong (fst post) period ∙ pres1 (snd post)

      over : (v : fst G) → abs (fst number v) ≡ 3 → fst q (fst (pre J.Q.fib) v) ≡ z
      over v p = natural v ∙ cong (fst (pre B.C)) (coordinate v)
        ∙ homPresℤ· (pre B.C) u (fst number v)
        ∙ cong (fst number v ℤ[ H ]·_) (law B.C Cover.spherical-cover)
        ∙ Triple.action H z twice (fst number v) p
        where
        natural : (t : fst G) → fst q (fst (pre J.Q.fib) t) ≡ fst (pre B.C) (fst axis t)
        natural = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
          cong (fst q) (law J.Q.fib f) ∙ cong ∣_∣₂ (sym (∘∙-assoc B.quote-bottom f a))
            ∙ sym (law B.C (B.quote-bottom ∘∙ f))

module ThirdStage where
  private
    module M = J.M
    module R = M.InDegree 12
    module L = C.K.LES
    into = π'∘∙Hom 11 C.pointed-cover
    inc = L.fib→A 11
    forget = J.Q.fib→A 11

    abstract
      faithful : isInjective forget
      faithful x p = PT.rec (ST.squash₂ _ _)
        (λ { (y , q) → sym q ∙ cong (fst (J.Q.B→fib 11)) (isContr→isProp (fifth-stem 1) y (1π' 13))
          ∙ pres1 (snd (J.Q.B→fib 11)) })
        (J.Q.Ker-fib→A⊂Im-B→fib 11 x p)

    module Along (a : S₊∙ 12 →∙ S₊∙ 11) where
      pre = Right.pre 10 (isConnectedFunSubtr 1 8 _ (isConnectedSuspMap 10 9)) a
      module D = Detect a pre (λ _ _ → refl)
        (Cyclic.Chart.period 1 (π'Gr 11 (S₊∙ 11)) (first 8) ∣ a ∣₂)

      abstract
        triangle : (x : fst G) → fst forget (fst (pre J.Q.fib) x) ≡ fst (pre J.stage) (fst K.forget x)
        triangle = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
          cong ∣_∣₂ (sym (∘∙-assoc (fst , refl) f a))

        cancel : fst inc (fst into ∣ a ∣₂) ≡ 1π' 12 → ∣ a ∣₂ ≡ 1π' 12
        cancel null = PT.rec (ST.squash₂ _ _) (λ { (v , p) →
          let zero = faithful _ (triangle v ∙ cong (fst (pre J.stage)) p
                       ∙ cong ∣_∣₂ (cong (_∘∙ a) (sym C.project-cover)
                         ∙ ∘∙-assoc (fst , refl) C.pointed-cover a) ∙ null)
          in post-injective 11 Cover.spherical-cover Cover.cover-connected ∣ a ∣₂
            (sym (D.over v (absolute (v , p))) ∙ cong (fst D.q) zero ∙ pres1 (snd D.q)) }) third-lift

    abstract
      cancel : (x : π' 12 (S₊∙ 11)) → fst inc (fst into x) ≡ 1π' 12 → x ≡ 1π' 12
      cancel = ST.elim (λ _ → isProp→isSet (λ f g → funExt λ _ → ST.squash₂ _ _ _ _)) Along.cancel

      injective : isInjective inc
      injective x null = PT.rec (ST.squash₂ _ _) (λ { (v , p) →
        sym p ∙ cong (fst into) (cancel v (cong (fst inc) p ∙ null)) ∙ pres1 (snd into) })
        (post-surjective 11 C.pointed-cover (isConnectedFunSubtr 13 1 _ C.pointed-cover-connected) x)

      include-onto : isSurjective (L.A→B 12)
      include-onto y = L.Ker-B→fib⊂Im-A→B 11 y
        (injective _ (L.Im-B→fib⊂Ker-fib→A 11 _ PT.∣ y , refl ∣₁))

    switch = π'∘∙Hom 12 J.identity
    read₃ = π'∘∙Hom 12 F.read-three
    read₂ = π'∘∙Hom 12 M.read

    abstract
      agrees : (x : π' 13 J.stage) →
        fst read₂ (fst switch x) ≡ fst read₃ (fst (L.A→B 12) x)
      agrees = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ∣_∣₂
        (sym (∘∙-assoc M.read J.identity u) ∙ cong (_∘∙ u) (sym N.read-agrees)
          ∙ ∘∙-assoc F.read-three N.include u)

      read-onto : isSurjective read₂
      read-onto x = PT.rec PT.squash₁ (λ { (v , p) → PT.map (λ { (w , q) →
        fst switch w , agrees w ∙ cong (fst read₃) q ∙ p }) (include-onto v) })
        (post-surjective 12 F.read-three (isConnectedFunSubtr 14 2 _ F.read-three-connected) x)

  abstract
    onto : isSurjective R.realize
    onto x = PT.map (λ { (v , p) → v , cong (Iso.fun (fst R.adj)) p ∙ Iso.sec (fst R.adj) x })
      (read-onto (Iso.inv (fst R.adj) x))

module Five where
  A₄ = π'Gr 12 (S₊∙ 4)
  A₅ = π'Gr 13 (S₊∙ 5)
  E₄ : GroupHom A₄ A₅
  E₄ = suspMapπ'Hom 12

  private
    module R = J.M.InDegree 12
    Fibre = π'Gr 12 J.Q.fib
    H = π'Gr 12 B.C
    q = B.L.A→B 12
    i = B.B.A→B 12
    out = π'∘∙Hom 12 project
    read = compGroupHom out R.realize
    module Rel = GroupStr (snd H)
    module M = GroupStr (snd Fibre)
    module Target = GroupStr (snd A₅)
    open IsGroupHom

    -- Two degrees higher than JamesBottomCollapse.zero→bottom.
    abstract
      kernel : (x : fst Fibre) → isInKer q x → isInIm i x
      kernel x p = PT.rec PT.squash₁ (λ { (v , t) → PT.map (λ { (y , eq) → y ,
        sym (triangle y) ∙ cong (fst (B.L.fib→A 12)) eq ∙ t }) (onto v) })
        (B.L.Ker-A→B⊂Im-fib→A 12 x p)
        where
        h : GroupHom A₄ (π'Gr 12 B.L.fib)
        h = π'∘∙Hom 12 B.bottom-comparison
        onto : isSurjective h
        onto = post-surjective 12 B.bottom-comparison
          B.bottom-comparison-connected
        triangle : (y : fst A₄) → fst (B.L.fib→A 12) (fst h y) ≡ fst i y
        triangle = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
          cong ∣_∣₂ (sym (∘∙-assoc (fst , refl) B.bottom-comparison f)
            ∙ cong (_∘∙ f) (ΣPathP (refl , sym (rUnit refl))))

      on-bottom : (x : fst A₄) → fst read (fst i x) ≡ fst E₄ x
      on-bottom x = cong (fst R.realize) (triangle x) ∙ R.realize-bottom x
        where
        triangle : (y : fst A₄) → fst out (fst i y) ≡ fst (J.M.Q.A→B 12) y
        triangle = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
          cong ∣_∣₂ (sym (∘∙-assoc project J.bottom f)
            ∙ cong (_∘∙ f) (ΣPathP (refl , sym (lUnit _))))

      onto-stage : isSurjective out
      onto-stage x = PT.map (λ { (y , p) → y , triangle y ∙ cong (fst e) p ∙ secEq e x })
        (J.Q.Ker-A→B⊂Im-fib→A 12 (invEq e x) (isContr→isProp (fifth-stem 1) _ _))
        where
        change : J.stage ≃∙ J.M.stage
        change = idEquiv _ , snd J.identity
        e : π' 13 J.stage ≃ π' 13 J.M.stage
        e = fst (π'Iso 12 change)
        triangle : (y : fst Fibre) → fst out y ≡ fst e (fst (J.Q.fib→A 12) y)
        triangle = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ∣_∣₂
          (cong (_∘∙ f) (ΣPathP (refl , lUnit (snd project)))
            ∙ ∘∙-assoc J.identity (fst , refl) f)

    module Along (a : S₊∙ 13 →∙ S₊∙ 11) where
      pre = Right.pre 11 (isConnectedFunSubtr 1 7 _ (isConnectedSuspMap 11 9)) a
      module D = Detect a pre (λ _ _ → refl)
        (Cyclic.Chart.period 1 (π'Gr 12 (S₊∙ 11)) (second-stem 7) ∣ a ∣₂)

      abstract
        killed : (v : fst G) → isInKer word v → isInKer read (fst (pre J.Q.fib) v)
        killed v p = natural v ∙ cong (fst after) p ∙ pres1 (snd after)
          where
          after : GroupHom (π'Gr 11 (S₊∙ 5)) A₅
          after = Pre.With.At.by a (S₊∙ 5)
          adj : (S₊∙ 11 →∙ J.Q.fib) → S₊∙ 12 →∙ S₊∙ 5
          adj f = botᵣ {A = S₊∙ 4} 11 (J.M.read ∘∙ (project ∘∙ f))
          eq : (f : S₊∙ 11 →∙ J.Q.fib) (b : S₊ 14) →
            fst (botᵣ {A = S₊∙ 4} 13 (J.M.read ∘∙ (project ∘∙ (f ∘∙ a)))) b ≡
            fst (adj f ∘∙ Pre.With.straight a) b
          eq f north = refl
          eq f south = refl
          eq f (merid t j) = refl
          natural : (t : fst G) → fst read (fst (pre J.Q.fib) t) ≡ fst after (fst word t)
          natural = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ∣_∣₂
            (ΣPathP (funExt (eq f) , rUnit refl) ∙ cong (adj f ∘∙_) (Pre.With.to-normal a))

    Correct : fst H → Type₀
    Correct y = PT.∥ Σ[ x ∈ fst Fibre ] (fst q x ≡ y) × isInKer read x ∥₁

    abstract
      correct : (y : fst H) → Correct y
      correct y = PT.rec PT.squash₁ (λ { (a , p) → subst Correct p (lifted a) })
        (post-surjective 12 Cover.spherical-cover Cover.cover-connected y)
        where
        lifted : (a : π' 13 (S₊∙ 11)) → Correct (fst (π'∘∙Hom 12 Cover.spherical-cover) a)
        lifted = ST.elim (λ _ → isProp→isSet PT.squash₁) λ a → PT.map (λ { (v , p , t) →
          fst (Along.pre a J.Q.fib) v , Along.D.over a v (cong abs p) , Along.killed a v t }) degree-three

      reduce : (x : fst Fibre) → isInIm E₄ (fst read x)
      reduce x = PT.rec PT.squash₁ (λ { (v , p , t) → PT.map (λ { (y , h) →
        y , sym (on-bottom y) ∙ cong (fst read) h ∙ pres· (snd read) x (M.inv v)
          ∙ cong (fst read x Target.·_) (presinv (snd read) v ∙ cong Target.inv t ∙ GroupTheory.inv1g A₅)
          ∙ Target.·IdR _ })
        (kernel (x M.· M.inv v) (pres· (snd q) x _ ∙ cong (fst q x Rel.·_)
          (presinv (snd q) v ∙ cong Rel.inv p) ∙ Rel.·InvR _)) }) (correct (fst q x))

  abstract
    onto : isSurjective E₄
    onto z = PT.rec PT.squash₁ (λ { (u , p) → PT.rec PT.squash₁
      (λ { (x , t) → PT.map (λ { (y , r) → y , r ∙ cong (fst R.realize) t ∙ p }) (reduce x) })
      (onto-stage u) }) (ThirdStage.onto z)
