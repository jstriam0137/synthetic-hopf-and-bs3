{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.EightRunProjection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Morphisms

private
  module EightRunSection where
    -- A lift of a suspended class through J₂→S⁴ gives a section of
    -- the pullback S² bundle. Compare the values at the two poles.
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Foundations.Univalence using (uaβ)
    open import Cubical.Foundations.HLevels using (isPropΠ)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
    open import Cubical.HITs.Susp using (north; south; merid; suspFun)
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
    import SyntheticGeometry.Cellular.HomotopyDimension as Dim
    import JamesRimPrimaryLift as J
    import StemSeven.JamesShear as A
    open import StemSeven.JamesEtaLift using (module W)
    open import StemSeven.EtaPre using (module With)
    open import StemSeven.EightRunRetract using (module Construction)

    private
      module At (a : A.Action) (b : S₊∙ 6 →∙ S₊∙ 3) where
        open Construction.Along a
        Section = (x : S₊ 7) → family (suspFun (fst b) x)

        move : (x : S₊ 6) → subst family (sym (merid (fst b x))) (ptSn 2) ≡ fst W.w (fst b x)
        move x = uaβ (e (fst b x)) (ptSn 2) ∙ cong (λ f → fst f (fst b x)) (snd a)

        vanishes : (s : Section) → s north ≡ ptSn 2 → s south ≡ ptSn 2 →
          ST.∣ W.w ∘∙ b ∣₂ ≡ 1π' 6
        vanishes s p r = cong ST.∣_∣₂ (constantPointed≡ (W.w ∘∙ b)
          (funExt λ x → sym (move x)
            ∙ cong (subst family (sym (merid (fst b x)))) (sym r)
            ∙ fromPathP (λ i → s (merid x (~ i))) ∙ p))

        use : (f : S₊∙ 7 →∙ J.stage) → J.collapse ∘∙ f ≡ suspMap 5 b →
          ST.∣ W.w ∘∙ b ∣₂ ≡ 1π' 6
        use f p = T.rec2 (ST.squash₂ _ _) (vanishes s) (point (s north)) (point (s south))
          where
          s : Section
          s x = subst family (cong (λ k → fst k x) (p ∙ sym (With.to-normal b))) (section (fst f x))
          point : (x : S₊ 2) → T.∥ x ≡ ptSn 2 ∥₁
          point x = Dim.inhabited (isConnectedPath 1 (isConnectedSubtr 2 1 (sphereConnected 2)) x (ptSn 2))

    abstract
      kills : (b : S₊∙ 6 →∙ S₊∙ 3) → isInIm (J.Q.A→B 6) ST.∣ suspMap 5 b ∣₂ →
        ST.∣ W.w ∘∙ b ∣₂ ≡ 1π' 6
      kills b = T.rec (ST.squash₂ _ _) λ { (x , p) → go x p }
        where
        go : (x : π' 7 J.stage) → fst (J.Q.A→B 6) x ≡ ST.∣ suspMap 5 b ∣₂ →
          ST.∣ W.w ∘∙ b ∣₂ ≡ 1π' 6
        go = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _)) λ f p →
          T.rec2 (ST.squash₂ _ _) (λ a → At.use a b f) A.exists
            (Iso.fun (ST.PathIdTrunc₀Iso {a = J.collapse ∘∙ f} {b = suspMap 5 b}) p)

private
  module EightRunHopf where
    -- If the Whitehead attaching map kills b in π₆ S³, then the
    -- suspension Eb is killed by two. The Hopf map first cancels
    -- on the left. Precomposition by Eb is additive.
    open import Cubical.Foundations.HLevels
    open import Cubical.Foundations.Equiv
    open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; invIso)
    open import Cubical.Data.Int using (ℤ; pos; abs→⊎; ·Comm)
    open import Cubical.Data.Sum.Base using (inl; inr)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereElim)
    open import Cubical.HITs.S1 using (base; isGroupoidS¹)
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
    open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap; S¹Hopf; hopfMap≡HopfMap')
    open import Cubical.Homotopy.Group.Pi3S2 using (IsoTotalSpaceJoin')
    open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
    open import Cubical.Homotopy.HopfInvariant.Homomorphism using (GroupHom-HopfInvariant-π')
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
    open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; ℤ·≡·; homPresℤ·; rUnitℤ·; ℤ·-negsuc)
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import HopfLiftDesuspension using (lift-over-sphere; suspend-composite-at)
    open import TwoSphereSquareInjective using (square-invariant; module W)
    open import StemSeven.EtaPre using (module With)

    private
      chart = isoToEquiv (invIso IsoTotalSpaceJoin')
      abstract
        mono : (g : S₊∙ 6 →∙ S₊∙ 3) → ST.∣ HopfMap ∘∙ g ∣₂ ≡ 1π' 6 → ST.∣ g ∣₂ ≡ 1π' 6
        mono g p = T.rec (ST.squash₂ _ _) (λ q →
          let h : (x : S₊ 6) → fst (fst chart (fst g x)) ≡ ptSn 2
              h x = cong (λ k → fst k x) q
              a : S₊ 6 → S¹Hopf (ptSn 2)
              a x = subst S¹Hopf (h x) (snd (fst chart (fst g x)))
              r : (x : S₊ 6) → a x ≡ a (ptSn 6)
              r = sphereElim 5 (λ x → isOfHLevelPlus' {n = 4} 2 (isGroupoidS¹ _ _)) refl
              v : (x : S₊ 6) → fst g x ≡ invEq chart (ptSn 2 , a (ptSn 6))
              v x = sym (retEq chart _) ∙ cong (invEq chart)
                ((λ i → h x i , subst-filler S¹Hopf (h x) (snd (fst chart (fst g x))) i)
                  ∙ cong (ptSn 2 ,_) (r x))
          in cong ST.∣_∣₂ (constantPointed≡ g (funExt λ x → v x ∙ sym (v (ptSn 6)) ∙ snd g)))
          (Iso.fun (ST.PathIdTrunc₀Iso {a = (Cubical.Homotopy.HopfInvariant.HopfMap.HopfMap' , refl) ∘∙ g}
            {b = const∙ _ _}) (cong ST.∣_∣₂ (cong (_∘∙ g) (sym hopfMap≡HopfMap')) ∙ p))

      G = π'Gr 6 (S₊∙ 4)
      End = π'Gr 2 (S₊∙ 3)
      H = GroupHom-HopfInvariant-π' 0
      c = compGroupHom (π'∘∙Hom 2 HopfMap) H
      open IsGroupHom
      id₃ = ST.∣ idfun∙ (S₊∙ 3) ∣₂

      module On (b : S₊∙ 6 →∙ S₊∙ 3) where
        y = ST.∣ suspMap 5 b ∣₂
        E = suspMapπ'Hom {A = S₊∙ 3} 2
        m = compGroupHom E (With.At.by b (S₊∙ 4))

        abstract
          unit : fst m id₃ ≡ y
          unit = cong ST.∣_∣₂ (sym (suspend-composite-at 2 5 (idfun∙ _) b)
            ∙ cong (suspMap 5) (∘∙-idʳ b))

          proportional : (x : fst End) → isInKer m x → fst c x ℤ[ G ]· y ≡ 1π' 7
          proportional x null = cong (_ℤ[ G ]· y) (cong (fst c) (snd gen)
            ∙ homPresℤ· c id₃ k ∙ sym (ℤ·≡· k z) ∙ ·Comm k z ∙ ℤ·≡· z k)
            ∙ homPresℤ· pow k z ∙ cong (z ℤ[ G ]·_)
              (cong (k ℤ[ G ]·_) (sym unit) ∙ sym (homPresℤ· m id₃ k)
                ∙ cong (fst m) (sym (snd gen)) ∙ null) ∙ rUnitℤ· G z
            where
            gen : Σ[ k ∈ ℤ ] x ≡ k ℤ[ End ]· id₃
            gen = πₙ'Sⁿ-gen-by-idfun 2 x
            k z : ℤ
            k = fst gen
            z = fst c id₃
            pow : GroupHom ℤGroup G
            pow = (_ℤ[ G ]· y) , Cubical.Algebra.Group.MorphismProperties.makeIsGroupHom
              (Cubical.Algebra.Group.ZAction.distrℤ· G y)

          kills : ST.∣ W.w ∘∙ b ∣₂ ≡ 1π' 6 → pos 2 ℤ[ G ]· y ≡ 1π' 7
          kills p = result (abs→⊎ _ 2 square-invariant)
            where
            l : Σ[ g ∈ (S₊∙ 3 →∙ S₊∙ 3) ] HopfMap ∘∙ g ≡ W.w
            l = lift-over-sphere 0 W.w
            d : S₊∙ 3 →∙ S₊∙ 3
            d = fst l
            null : ST.∣ d ∘∙ b ∣₂ ≡ 1π' 6
            null = mono (d ∘∙ b) (cong ST.∣_∣₂ (sym (∘∙-assoc HopfMap d b) ∙ cong (_∘∙ b) (snd l)) ∙ p)
            eq : fst H W.square ℤ[ G ]· y ≡ 1π' 7
            eq = cong (_ℤ[ G ]· y) (cong (fst H) (cong ST.∣_∣₂ (sym (snd l))))
              ∙ proportional ST.∣ d ∣₂ (cong ST.∣_∣₂ (sym (suspend-composite-at 2 5 d b))
                ∙ cong (fst (suspMapπ'Hom {A = S₊∙ 3} 5)) null
                ∙ pres1 (snd (suspMapπ'Hom {A = S₊∙ 3} 5)))
            module K = GroupStr (snd G)
            result : (fst H W.square ≡ pos 2) Cubical.Data.Sum.Base.⊎ (fst H W.square ≡ Cubical.Data.Int.negsuc 1) →
              pos 2 ℤ[ G ]· y ≡ 1π' 7
            result (inl u) = cong (_ℤ[ G ]· y) (sym u) ∙ eq
            result (inr u) = sym (GroupTheory.invInv G _) ∙ cong K.inv
              (sym (ℤ·-negsuc G 1 y) ∙ cong (_ℤ[ G ]· y) (sym u) ∙ eq) ∙ GroupTheory.inv1g G

    open On public using (kills)

-- The top projection of π₇ J₂(S²) has zero Hopf invariant.
-- The quaternionic splitting therefore desuspends it. The section
-- obstruction of the S² bundle then shows it is annihilated by two.
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Int using (ℤ; abs; pos; ·rCancel)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Homotopy.HopfInvariant.Homomorphism using (GroupHom-HopfInvariant-π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·)
open import StemSeven.JamesFibre using (Map; Chart)
open import StemSeven.JamesSuspension using (first; first-invariant; unit)
import StemSeven.JamesCoordinates as C

import StemSeven.RimRunZero as Z
import JamesRimPrimaryLift as J

G = π'Gr 6 (S₊∙ 4)
project = J.Q.A→B 6
H = GroupHom-HopfInvariant-π' 2

private
  open IsGroupHom
  module U = GroupStr (snd G)
  module V = GroupStr (snd ℤGroup)
  abstract
    killed : (u : π' 6 (S₊∙ 3)) → isInIm project (fst first u) →
      pos 2 ℤ[ G ]· fst first u ≡ 1π' 7
    killed = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _))
      λ b p → EightRunHopf.kills b (EightRunSection.kills b p)

module On (q : Map) (s : Chart q) where
  private
    module B = C.On q s 5
    module D = GroupStr (snd B.D)
    post = B.Q.A→B 6
    Q = ST.∣ q ∣₂
    v = fst H Q
    id₇ = ST.∣ idfun∙ (S₊∙ 7) ∣₂

    abstract
      detects : (x : π' 7 (S₊∙ 7)) → isInKer H (fst post x) → x ≡ 1π' 7
      detects x p = snd (πₙ'Sⁿ-gen-by-idfun 6 x) ∙ cong (_ℤ[ π'Gr 6 (S₊∙ 7) ]· id₇)
        (·rCancel v k (pos 0) (ℤ·≡· k v ∙ cong (k ℤ[ ℤGroup ]·_) (sym (cong (fst H)
          (cong ST.∣_∣₂ (∘∙-idˡ q)))) ∙ sym (homPresℤ· H (fst post id₇) k)
          ∙ cong (fst H) (sym (homPresℤ· post id₇ k) ∙ cong (fst post)
            (sym (snd (πₙ'Sⁿ-gen-by-idfun 6 x)))) ∙ p)
          (λ a → snotz (sym (unit q s) ∙ cong abs a)))
        where
        k : ℤ
        k = fst (πₙ'Sⁿ-gen-by-idfun 6 x)

  abstract
    desuspend : (x : fst G) → isInKer H x → isInIm first x
    desuspend x p = T.∣ a , sym (GroupTheory.·CancelR G (U.inv y) (zero ∙ sym (U.·InvR y))) ∣₁
      where
      a : π' 6 (S₊∙ 3)
      a = fst (B.representative x)
      y d : fst G
      y = fst first a
      d = x U.· U.inv y
      null : isInKer B.∂ d
      null = pres· (snd B.∂) x _ ∙ cong (fst B.∂ x D.·_)
        (presinv (snd B.∂) y ∙ cong D.inv (snd (B.representative x))) ∙ D.·InvR _
      h : isInKer H d
      h = pres· (snd H) x _ ∙ cong₂ V._·_ p (presinv (snd H) y
        ∙ cong V.inv (first-invariant a)) ∙ V.·InvR _
      zero : d ≡ 1π' 7
      zero = T.rec (ST.squash₂ _ _) (λ { (u , r) → sym r ∙
        cong (fst post) (detects u (cong (fst H) r ∙ h)) ∙ pres1 (snd post) })
        (B.Q.Ker-B→fib⊂Im-A→B 5 d null)

    twice : (x : π' 7 J.stage) → pos 2 ℤ[ G ]· fst project x ≡ 1π' 7
    twice x = T.rec (ST.squash₂ _ _) (λ { (a , p) → cong (pos 2 ℤ[ G ]·_) (sym p)
      ∙ killed a T.∣ x , sym p ∣₁ }) (desuspend (fst project x) (Z.zero x))
