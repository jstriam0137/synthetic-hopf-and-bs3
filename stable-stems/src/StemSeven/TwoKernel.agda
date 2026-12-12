{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.TwoKernel where

open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Morphisms

private
  module BottomMono where
    -- The degree-three relative class also controls π₁₂ of the collapse.
    -- Its precomposition with any suspended β lifts 3(u ∘ β), which is
    -- just u ∘ β since the target group has exponent two.
    open import Cubical.Foundations.Equiv using (invEq; retEq)
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.GroupoidLaws using (rUnit)
    open import Cubical.Data.Int using (pos; ℤ; abs; ·rCancel)
    open import Cubical.Data.Nat using (snotz)
    open import Cubical.Data.Sigma using (ΣPathP)
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Group.Base
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; isConnectedSuspMap)
    open import Cubical.Homotopy.Connected using (isConnectedFunSubtr; isConnectedSuc→isSurjection)
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono; GroupEquiv→GroupHom)
    open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·; rUnitℤ·ℤ)
    open import HopfKernel.AttachmentKernel using (post-surjective; post-injective)
    open import StemThree.BoundTransfers using (group-surjection-bound)
    open import StemSeven.JamesExplicitThree using (degree-three)
    open import StemSeven.JamesCoefficient using (absolute)
    open import StemSeven.JamesInteger using (G; U; u; axis; bottom; number; normalized; degree; project-hom; vanishes)
    open import StemSeven.JamesDescent using (module Tiny)
    import StemSeven.EtaPre as Pre
    import StemSeven.JamesBottomCollapse as B
    import StemSeven.JamesBottomLift as J
    import StemSeven.JamesBottomCover as Cover
    import StemSeven.JamesBound as Bound
    import StemSeven.JamesKernel as K
    import StemSeven.JamesAttaching as A
    import StemSeven.JamesTop as Top

    private
      open IsGroupHom
      X = π'Gr 10 (S₊∙ 4)
      Y = π'Gr 11 B.C
      module V = GroupStr (snd Y)
      δ = B.L.B→fib 10
      to = π'∘∙Hom 10 B.bottom-comparison
      inc = B.L.fib→A 10
      cover = π'∘∙Hom 11 Cover.spherical-cover
      collapse = B.L.A→B 11

      abstract
        onto : isSurjective cover
        onto = post-surjective 11 Cover.spherical-cover (isConnectedFunSubtr 13 1 _ Cover.cover-connected)

        triple : (v : fst Y) → pos 3 ℤ[ Y ]· v ≡ v
        triple v = cong (v V.·_) (cong (v V.·_) (V.·IdR v) ∙ Tiny.square Y
          (group-surjection-bound cover onto Bound.twelve-eleven) v) ∙ V.·IdR v

        over : (k : fst G) → fst number k ≡ pos 3 → fst axis k ≡ pos 3 ℤ[ U ]· u
        over k p = sym (retEq (fst degree) (fst axis k))
          ∙ cong (invEq (fst degree))
            (p ∙ sym (homPresℤ· (GroupEquiv→GroupHom degree) u (pos 3)
              ∙ cong (pos 3 ℤ[ ℤGroup ]·_) normalized ∙ rUnitℤ·ℤ (pos 3)))
          ∙ retEq (fst degree) _

      module Suspended (β : S₊∙ 11 →∙ S₊∙ 10) where
        module P = Pre.With β
        v = fst cover ST.∣ suspMap 10 β ∣₂

        realize : (k : fst G) → fst number k ≡ pos 3 →
          fst collapse (fst (P.At.by J.Q.fib) k) ≡ v
        realize k p = P.commute B.quote-bottom k ∙ cong (fst (P.At.by B.C)) (over k p)
          ∙ homPresℤ· (P.At.by B.C) u (pos 3) ∙ triple v

        covered : isInIm collapse v
        covered = PT.map (λ { (k , p , _) → fst (P.At.by J.Q.fib) k , realize k p }) degree-three

      abstract
        all : (a : π' 12 (S₊∙ 11)) → isInIm collapse (fst cover a)
        all = ST.elim (λ _ → isProp→isSet PT.squash₁) λ f → PT.rec PT.squash₁
          (λ { (β , p) → subst (isInIm collapse) (cong (fst cover) (cong ST.∣_∣₂ p))
            (Suspended.covered β) })
          (isConnectedSuc→isSurjection {n = 8} (isConnectedSuspMap 10 9) f)

        triangle : (x : fst X) → fst inc (fst to x) ≡ fst bottom x
        triangle = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
          cong ST.∣_∣₂ (sym (∘∙-assoc (fst , refl) B.bottom-comparison f) ∙ cong (_∘∙ f)
            (ΣPathP (refl , sym (rUnit refl))))

    abstract
      collapse-onto : isSurjective collapse
      collapse-onto y = PT.rec PT.squash₁
        (λ { (a , p) → subst (isInIm collapse) p (all a) }) (onto y)

      bottom-injective : isInjective bottom
      bottom-injective x p = post-injective 10 B.bottom-comparison
        (isConnectedFunSubtr 13 1 _ B.bottom-comparison-connected) _
        (PT.rec (ST.squash₂ _ _) (λ { (y , q) → sym q
          ∙ B.L.Im-A→B⊂Ker-B→fib 10 y (collapse-onto y) })
          (B.L.Ker-fib→A⊂Im-B→fib 10 (fst to x) (triangle x ∙ p)))

    private
      T = π'Gr 10 Top.J₂.stage

      module Step (e : isContr (π' 11 (S₊∙ 7))) where
        point = fst (A.unique e)
        p = fst point
        c = fst number p

        factor : (x : fst X) (k : ℤ) →
          k ℤ[ T ]· K.generator ≡ fst Bound.Four.bottom x → x ≡ 1π' 11
        factor x k path = bottom-injective x (sym equality ∙ cong (_ℤ[ G ]· p) zero)
          where
          equality : k ℤ[ G ]· p ≡ fst bottom x
          equality = isInjective→isMono project-hom (K.project-injective e)
            (homPresℤ· project-hom p k ∙ cong (k ℤ[ T ]·_) (K.over point)
              ∙ path ∙ sym (K.on-bottom x))
          zero : k ≡ pos 0
          zero = ·rCancel c k (pos 0)
            (ℤ·≡· k c ∙ sym (homPresℤ· number p k)
              ∙ cong (fst number) equality ∙ vanishes _ PT.∣ x , refl ∣₁
              ∙ sym (ℤ·≡· (pos 0) c)) (λ z → snotz (sym (absolute point) ∙ cong abs z))

    abstract
      second-injective : isContr (π' 11 (S₊∙ 7)) → isInjective Bound.Four.suspension
      second-injective e x p = PT.rec (ST.squash₂ _ _)
        (λ { (k , q) → Step.factor e x k q })
        (K.span (fst Bound.Four.bottom x) (Top.Real.realize-bottom x ∙ p))

private
  module FourKernel where
    -- Sharpen the exponent-eight kernel estimate. Double suspension
    -- S³ → S⁵ on the seventh stem is injective. Only the two
    -- intervening suspension kernels at S⁵ and S⁶ remain.
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Nat.Base using (ℕ)
    open import Cubical.Homotopy.Group.Base using (π'; 1π')
    open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import StemThree.FiniteFamilyBound using (Bound; ImageBound)
    open import StemSeven.Projection using (Projection; SphereFibre)
    open import StemSeven.FromThree using (S)
    open import StemSeven.JamesFibre using (Map; Chart)
    open BottomMono public using (bottom-injective; second-injective)
    open import StemSeven.SixKernel public using (first; two; four; E)
    import StemSeven.SixKernel as Old
    import StemSeven.OddKernel as K
    import StemSeven.Parity as P

    module Lower (q : Map) (s : Chart q) (e : isContr (π' 11 (S₊∙ 7))) where
      open Old.Lower q s e public using (first-onto; first-injective; first-equivalence)
      abstract
        two-injective : isInjective two
        two-injective x p = first-injective x (second-injective e (fst first x) p)

        bound : (n : ℕ) → ImageBound n (fst two) → Bound n (fst S)
        bound n bd m f = PT.map (λ { (labels , r) → labels ,
          λ i j p → isInjective→isMono two two-injective (r i j p) }) (bd m f)

        kernel : (x : fst S) → isInKer four x → pos 4 ℤ[ S ]· x ≡ 1π' 10
        kernel x p = two-injective _ (homPresℤ· two x (pos 4) ∙ K.kernel (fst two x) p)

    module On (q : Map) (s : Chart q) (e : isContr (π' 11 (S₊∙ 7)))
      (h : Projection) (t : SphereFibre h) where
      abstract
        kernel : (x : fst S) → isInKer E x → pos 4 ℤ[ S ]· x ≡ 1π' 10
        kernel x p = Lower.kernel q s e x (P.On.mono h t (fst four x) p)

private
  module FiveComposite where
    -- All composites S¹² → S⁹ → S⁵ vanish. First desuspend both legs.
    -- The S⁸ → S⁴ leg splits into a class through S⁷ and a suspension
    -- from π₇ S³. By η₆-surjectivity that suspension also factors through
    -- S⁷. Precomposition with a suspension is additive, and π₁₁ S⁷ = 0.
    open import Cubical.Foundations.Pointed
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Group.Base
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; isConnectedSuspMap)
    open import Cubical.Homotopy.Connected using (isConnectedSuc→isSurjection)
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import HopfLiftDesuspension using (suspend-composite-at)
    open import StemSeven.JamesFibre using (Map; Chart)
    open import StemSeven.JamesThirdStem using (EtaOnto)
    open import StemSeven.JamesEta using (η₆; η₇)
    open import StemSeven.JamesCorrection using (precompose)
    open import StemSeven.JamesFourth using (E₄; first-onto)
    import StemSeven.EtaPre as Pre
    import StemSeven.JamesCoordinates as C
    import StemSeven.JamesBound as B
    import StemSeven.OddKernel as K

    private
      open IsGroupHom

      module Compare {A D V : Group₀} (b : GroupHom A D) (f : GroupHom A V) where
        module U = GroupStr (snd A)
        module W = GroupStr (snd D)
        module X = GroupStr (snd V)
        abstract
          same : ((x : fst A) → isInKer b x → isInKer f x) →
            (x y : fst A) → fst b y ≡ fst b x → isInKer f y → isInKer f x
          same ker x y p z = sym clean ∙ ker d null
            where
            d : fst A
            d = x U.· U.inv y
            null : isInKer b d
            null = pres· (snd b) x _ ∙ cong (fst b x W.·_) (presinv (snd b) y ∙ cong W.inv p)
              ∙ W.·InvR _
            clean : fst f d ≡ fst f x
            clean = pres· (snd f) x _ ∙ cong (fst f x X.·_)
              (presinv (snd f) y ∙ cong X.inv z ∙ GroupTheory.inv1g V) ∙ X.·IdR _

      module M = B.Five.M
      forget : M.Q.fib →∙ M.X
      forget = fst , refl
      rim = forget ∘∙ M.rim

    module On (q : Map) (s : Chart q) (e : isContr (π' 11 (S₊∙ 7))) (eta : EtaOnto) where
      private
        module L = C.On q s 6

        module Precompose (γ : S₊∙ 10 →∙ S₊∙ 7) where
          module P = Pre.With γ
          pre = P.At.by (S₊∙ 4)

          abstract
            through : (a : S₊∙ 7 →∙ S₊∙ 4) (v : π' 8 (S₊∙ 7)) →
              isInKer pre (fst (π'∘∙Hom 7 a) v)
            through a v = sym (P.commute a v)
              ∙ cong (fst (π'∘∙Hom 10 a)) (isContr→isProp e _ (1π' 11))
              ∙ pres1 (snd (π'∘∙Hom 10 a))

            after-q : (x : fst L.A) → isInKer L.∂ x → isInKer pre x
            after-q x z = PT.rec (ST.squash₂ _ _) (λ { (u , p) →
              cong (fst pre) (sym p) ∙ through q u }) (L.Q.Ker-B→fib⊂Im-A→B 6 x z)

            after-eta : (u : π' 6 (S₊∙ 3)) → isInKer pre (fst L.E (precompose u))
            after-eta = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
              cong (fst pre) (cong ST.∣_∣₂ (suspend-composite-at 5 6 f η₆))
              ∙ through (suspMap 5 f) ST.∣ η₇ ∣₂

            all : (x : fst L.A) → isInKer pre x
            all x = Compare.same L.∂ pre after-q x _ (snd (L.representative x))
              (PT.rec (ST.squash₂ _ _) (λ { (u , p) →
                cong (fst pre) (cong (fst L.E) (sym p)) ∙ after-eta u })
                (eta (fst (L.representative x))))

        abstract
          down : (a : S₊∙ 8 →∙ S₊∙ 4) (b : S₊∙ 11 →∙ S₊∙ 8) →
            ST.∣ a ∘∙ b ∣₂ ≡ 1π' 11
          down a b = PT.rec (ST.squash₂ _ _) (λ { (γ , p) →
            cong ST.∣_∣₂ (cong (a ∘∙_) (sym p)) ∙ Precompose.all γ ST.∣ a ∣₂ })
            (isConnectedSuc→isSurjection {n = 3} (isConnectedSuspMap 9 6) b)

          up : (x : π' 8 (S₊∙ 4)) (b : S₊∙ 11 →∙ S₊∙ 8) →
            ST.map (_∘∙ suspMap 10 b) (fst E₄ x) ≡ 1π' 12
          up = ST.elim (λ _ → isProp→isSet (λ f g → funExt λ b → ST.squash₂ _ _ (f b) (g b)))
            λ a b → cong ST.∣_∣₂ (sym (suspend-composite-at 7 10 a b))
              ∙ cong (fst B.Four.suspension) (down a b) ∙ pres1 (snd B.Four.suspension)

      abstract
        vanishes : (f : S₊∙ 9 →∙ S₊∙ 5) (g : S₊∙ 12 →∙ S₊∙ 9) →
          ST.∣ f ∘∙ g ∣₂ ≡ 1π' 12
        vanishes f g = PT.rec2 (ST.squash₂ _ _) (λ { (x , p) (b , q) →
          cong ST.∣_∣₂ (cong (f ∘∙_) (sym q))
          ∙ cong (ST.map (_∘∙ suspMap 10 b)) (sym p) ∙ up x b })
          (first-onto ST.∣ f ∣₂) (isConnectedSuc→isSurjection {n = 4} (isConnectedSuspMap 10 7) g)

        column-zero : (a : π' 12 (S₊∙ 9)) → isInKer K.Five.column a
        column-zero = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
          cong ST.∣_∣₂ (sym (∘∙-assoc forget M.rim f)) ∙ vanishes rim f

        third-injective : isInjective B.Five.suspension
        third-injective y p = PT.rec (ST.squash₂ _ _)
          (λ { (a , z) → sym z ∙ column-zero a }) (K.Five.trace (1 , refl) (0 , refl) y p)

-- The first three suspensions of π₁₀ S³ are injective.  At the
-- fourth the entire possible kernel comes from a single two-element
-- bound, π₁₃ S¹¹. The last two together preserve this kernel exactly.
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; isConnectedSuspMap)
open import Cubical.Homotopy.Connected using (isConnectedSuc→isSurjection)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; isInjective→isMono)
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.FiniteFamilyBound using (Bound; ImageBound; image-via; source-bound)
open import StemThree.BoundTransfers using (group-surjection-bound)
open import StemSeven.Projection using (D₇; Projection; SphereFibre)
open import StemSeven.FromThree using (S)
open import StemSeven.JamesFibre using (Map; Chart)
open import StemSeven.JamesThirdStem using (EtaOnto)
open FourKernel public using (first; two; four; E)

import StemSeven.OddKernel as K
import StemSeven.JamesBound as B
import StemSeven.JamesDescent as D
import StemSeven.Parity as P

three : GroupHom S D.UpSix.S
three = compGroupHom two B.Five.suspension

private
  abstract
    twelve : Bound 2 (π' 12 (S₊∙ 10))
    twelve = group-surjection-bound (suspMapπ'Hom {A = S₊∙ 9} 10)
      (ST.elim (λ _ → isProp→isSet PT.squash₁) λ f → PT.map
        (λ { (g , p) → ST.∣ g ∣₂ , cong ST.∣_∣₂ p })
        (isConnectedSuc→isSurjection {n = 6} (isConnectedSuspMap 10 8) f)) B.eleven-nine

    thirteen : Bound 2 (π' 13 (S₊∙ 11))
    thirteen = group-surjection-bound (suspMapπ'Hom {A = S₊∙ 10} 11)
      (ST.elim (λ _ → isProp→isSet PT.squash₁) λ f → PT.map
        (λ { (g , p) → ST.∣ g ∣₂ , cong ST.∣_∣₂ p })
        (isConnectedSuc→isSurjection {n = 7} (isConnectedSuspMap 11 9) f)) twelve

  module Restrict {A : Group₀} (f : GroupHom S A) (inj : isInjective three)
    (recover : (x : fst S) → isInKer f x → isInKer four x) where
    read : fst (kerGroup f) → fst D.UpSix.S
    read x = fst three (fst x)

    control : ImageBound 2 read
    control = image-via read (fst K.Six.column)
      (λ { (x , p) → K.Six.trace (3 , refl) (2 , refl) (fst three x) (recover x p) })
      (source-bound (fst K.Six.column) thirteen)

    small : Bound 2 (fst (kerGroup f))
    small m g = PT.map (λ { (lab , r) → lab , λ i j p →
      kerGroup≡ f (isInjective→isMono three inj (r i j p)) }) (control m g)

module Lower (q : Map) (s : Chart q) (e : isContr (π' 11 (S₊∙ 7))) (eta : EtaOnto) where
  open FourKernel.Lower q s e public using (first-onto; first-injective; first-equivalence; two-injective)
  open FiveComposite.On q s e eta public using (third-injective; vanishes)
  abstract
    three-injective : isInjective three
    three-injective x p = two-injective x (third-injective _ p)

    kernel : (x : fst S) → isInKer four x → pos 2 ℤ[ S ]· x ≡ 1π' 10
    kernel x p = three-injective _ (homPresℤ· three x (pos 2) ∙ K.at-six (fst three x) p)

    small : Bound 2 (fst (kerGroup four))
    small = Restrict.small four three-injective (λ _ p → p)

module On (q : Map) (s : Chart q) (e : isContr (π' 11 (S₊∙ 7))) (eta : EtaOnto)
  (h : Projection) (t : SphereFibre h) where
  private
    module L = Lower q s e eta
  abstract
    recover : (x : fst S) → isInKer E x → isInKer four x
    recover x p = P.On.mono h t (fst four x) p

    kernel : (x : fst S) → isInKer E x → pos 2 ℤ[ S ]· x ≡ 1π' 10
    kernel x p = L.kernel x (recover x p)

    small : Bound 2 (fst (kerGroup E))
    small = Restrict.small E L.three-injective recover
