{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenParity where

-- Reflection and the James coordinate identify the kernel of H.
-- All degree parameters are specialized at S¹⁴, as in StemSeven.SixParity.
private
 module Suspension where

  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.GroupoidLaws using (symDistr)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
  open import Cubical.Data.Nat using (isSetℕ)
  open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
  open import Cubical.HITs.Susp.Base using (north; south; merid)
  open import Cubical.HITs.Pushout using (inl; inr; push)
  import Cubical.HITs.SetTruncation as ST
  import Cubical.HITs.Truncation as T
  open import Cubical.ZCohomology.Base using (coHom; coHomK)
  open import Cubical.ZCohomology.GroupStructure using (coHomFun; -ₕ_; -ₖ_)
  open import Cubical.ZCohomology.Groups.Sn using (Hⁿ-Sⁿ≅ℤ)
  open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
  open import Cubical.ZCohomology.RingStructure.RingLaws using (-ₕDistₗᵣ)
  open import Cubical.Homotopy.HopfInvariant.Base
    using (HopfInvariantPush; Hopfα; Hopfα-Iso; Hopfβ-Iso; SphereHopfCohomIso; HIPSphereCohomIso; HopfInvariant)
  open import Cubical.HITs.Sn using (invSphere'; σSn)
  open import Cubical.HITs.Susp.Base using (suspFun)
  open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
  open import Cubical.Data.Int using (ℤ; pos; negsuc; -_; posNotnegsuc; negsucNotpos; isSetℤ)
  open import Cubical.Data.Nat.Base using (zero; suc)
  import Cubical.Data.Empty as Empty
  open import Cubical.Homotopy.Group.Base using (-Π)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
  open import Cubical.Homotopy.HopfInvariant.Homomorphism using (GroupHom-HopfInvariant-π')
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Homotopy.Group.Base using (π'Gr)

  reflection : S₊∙ 14 →∙ S₊∙ 14
  reflection = invSphere' , refl

  module Compare (f : S₊∙ 27 →∙ S₊∙ 14) where
    g = reflection ∘∙ f
    private
      Cone = HopfInvariantPush 12
      cone : Cone (fst f) → Cone (fst g)
      cone (inl x) = inl x
      cone (inr y) = inr (fst reflection y)
      cone (push a i) = push a i

      -- On the bottom sphere, pullback along reflection negates its cocycle.
      negative : (x : S₊ 14) → Path (coHomK 14) T.∣ fst reflection x ∣ₕ (-ₖ_ {n = 14} T.∣ x ∣ₕ)
      negative north = refl
      negative south = refl
      negative (merid a i) j = T.∣ symDistr (merid a) (sym (merid north)) j i ∣ₕ

      bottom : coHomFun 14 cone (Hopfα 12 g) ≡ -ₕ Hopfα 12 f
      bottom = sym (Iso.ret low _) ∙ cong (Iso.inv low) middle ∙ Iso.ret low _
        where
        low = HIPSphereCohomIso 12 f
        middle : Iso.fun low (coHomFun 14 cone (Hopfα 12 g)) ≡ Iso.fun low (-ₕ Hopfα 12 f)
        middle = cong ST.∣_∣₂ (funExt negative)

      -- The comparison fixes the attaching S²⁷, including its orientation.
      top-f = fst (SphereHopfCohomIso 12 f)
      top-g = fst (SphereHopfCohomIso 12 g)

      top-naturality : (z : coHom 27 (S₊ 27)) →
        coHomFun 28 cone (fst top-g z) ≡ fst top-f z
      top-naturality = ST.elim (λ _ → ST.isSetPathImplicit)
        (λ v → cong ST.∣_∣₂ (funExt λ { (inl _) → refl ; (inr _) → refl ; (push a i) → refl }))

      coordinates : (y : coHom 28 (Cone (fst g))) →
        Iso.fun (fst (Hopfβ-Iso 12 f)) (coHomFun 28 cone y) ≡ Iso.fun (fst (Hopfβ-Iso 12 g)) y
      coordinates y = cong (Iso.fun (fst (Hⁿ-Sⁿ≅ℤ 26)))
        (cong (invEq top-f) (cong (coHomFun 28 cone) (sym (secEq top-g y))
            ∙ top-naturality (invEq top-g y)) ∙ retEq top-f _)

      square-coordinate : (u : S₊∙ 27 →∙ S₊∙ 14) → HopfInvariant 12 u ≡
        Iso.fun (fst (Hopfβ-Iso 12 u)) (Hopfα 12 u ⌣ Hopfα 12 u)
      square-coordinate u = cong (Iso.fun (fst (Hopfβ-Iso 12 u)))
        (cong (λ p → subst (λ k → coHom k (Cone (fst u))) p (Hopfα 12 u ⌣ Hopfα 12 u))
          (isSetℕ 28 28 _ refl) ∙ transportRefl _)

    reflection-preserves-invariant : HopfInvariant 12 g ≡ HopfInvariant 12 f
    reflection-preserves-invariant = square-coordinate g ∙ sym (coordinates (Hopfα 12 g ⌣ Hopfα 12 g))
      ∙ cong (Iso.fun (fst (Hopfβ-Iso 12 f))) (cong₂ _⌣_ bottom bottom ∙ -ₕDistₗᵣ 14 14 (Hopfα 12 f) (Hopfα 12 f))
      ∙ sym (square-coordinate f)

  straight : (S₊∙ 26 →∙ S₊∙ 13) → S₊∙ 27 →∙ S₊∙ 14
  straight θ = suspFun (fst θ) , refl

  private
    natural : (θ : S₊∙ 26 →∙ S₊∙ 13) (x : S₊ 26)
      → cong (fst (straight θ)) (σSn 26 x) ≡ σSn 13 (fst θ x)
    natural θ x = cong-∙ (fst (straight θ)) (merid x) (sym (merid (pt (S₊∙ 26))))
      ∙ cong (λ z → merid (fst θ x) ∙ sym (merid z)) (snd θ)

    reflected : (θ : S₊∙ 26 →∙ S₊∙ 13) → reflection ∘∙ straight θ ≡ -Π (straight θ)
    fst (reflected θ k) north = north
    fst (reflected θ k) south = north
    fst (reflected θ k) (merid x j) = natural θ x (~ k) (~ j)
    snd (reflected θ k) = sym (rUnit refl) k

    self-negative : (z : ℤ) → z ≡ - z → z ≡ pos 0
    self-negative (pos zero) _ = refl
    self-negative (pos (suc n)) p = Empty.rec (posNotnegsuc (suc n) n p)
    self-negative (negsuc n) p = Empty.rec (negsucNotpos n (suc n) p)

  invariant-zero : (θ : S₊∙ 26 →∙ S₊∙ 13) → fst (GroupHom-HopfInvariant-π' 12) ST.∣ straight θ ∣₂ ≡ pos 0
  invariant-zero θ = self-negative _ (sym (Compare.reflection-preserves-invariant s)
    ∙ cong (λ x → fst H ST.∣ x ∣₂) (reflected θ) ∙ IsGroupHom.presinv (snd H) ST.∣ s ∣₂)
    where s = straight θ
          H = GroupHom-HopfInvariant-π' 12

  first = suspMapπ'Hom {A = S₊∙ 13} 25

  private
    straight-susp : (f : S₊∙ 26 →∙ S₊∙ 13) → straight f ≡ suspMap 25 f
    straight-susp f k .fst north = north
    straight-susp f k .fst south = merid (pt (S₊∙ 13)) (~ k)
    straight-susp f k .fst (merid a i) = compPath-filler (merid (fst f a)) (sym (merid (pt (S₊∙ 13)))) k i
    straight-susp f k .snd = refl

  abstract
    first-invariant : (a : fst (π'Gr 25 (S₊∙ 13))) → fst (GroupHom-HopfInvariant-π' 12) (fst first a) ≡ pos 0
    first-invariant = ST.elim (λ _ → isProp→isSet (isSetℤ _ _)) λ f →
      cong (λ g → fst (GroupHom-HopfInvariant-π' 12) ST.∣ g ∣₂) (sym (straight-susp f)) ∙ invariant-zero f

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Group.Morphisms
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Homotopy.HopfInvariant.Homomorphism using (GroupHom-HopfInvariant-π')
open import Cubical.Data.Unit using (tt)
open import Cubical.Foundations.Isomorphism using (invIso)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.Data.Int using (abs)
import HopfKernel.WhiteheadSquare as Squares
import HopfKernel.Brunerie as B
import JamesExact
open Suspension public using (first; first-invariant)
module W = B.Critical 12
module I = Squares.Whitehead.Even 12 (invIso (IsoSphereJoin 13 13)) refl tt
H = GroupHom-HopfInvariant-π' 12
x = W.square
A = W.G

abstract
  absolute : abs (fst H x) ≡ 2
  absolute = I.whitehead-invariant

private
  module RankOneKernel where
    -- Two integer coordinates on a group have the same kernel if one
    -- factors through the other and takes a nonzero value.
    open import Cubical.Data.Int using (ℤ; pos; ·rCancel; ·Comm)
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·; rUnitℤ·)

    module On (A : Group₀) (p h : GroupHom A ℤGroup)
      (kernel : (x : fst A) → isInKer p x → isInKer h x)
      (w : fst A) (nz : ¬ isInKer h w) where

      private
        module G = GroupStr (snd A)
        module Z = GroupStr (snd ℤGroup)
        open IsGroupHom

        same : (u v : fst A) → fst p u ≡ fst p v → fst h u ≡ fst h v
        same u v e = GroupTheory.·CancelR ℤGroup (Z.inv (fst h v))
          (sym (pres· (snd h) u _ ∙ cong (fst h u Z.·_) (presinv (snd h) v))
            ∙ kernel (u G.· G.inv v)
              (pres· (snd p) u _ ∙ cong₂ Z._·_ e (presinv (snd p) v) ∙ Z.·InvR _)
            ∙ sym (Z.·InvR _))

      abstract
        reflect : (x : fst A) → isInKer h x → isInKer p x
        reflect x z = ·rCancel (fst h w) (fst p x) (pos 0)
          (ℤ·≡· (fst p x) (fst h w) ∙ sym (homPresℤ· h w (fst p x))
            ∙ same (fst p x ℤ[ A ]· w) (fst p w ℤ[ A ]· x)
              (homPresℤ· p w (fst p x) ∙ sym (ℤ·≡· (fst p x) (fst p w))
               ∙ ·Comm (fst p x) (fst p w) ∙ ℤ·≡· (fst p w) (fst p x)
               ∙ sym (homPresℤ· p x (fst p w)))
            ∙ homPresℤ· h x (fst p w) ∙ cong (fst p w ℤ[ ℤGroup ]·_) z
            ∙ rUnitℤ· ℤGroup (fst p w) ∙ sym (ℤ·≡· (pos 0) (fst h w)))
          nz

private
  module JamesKernel where
    open import Cubical.Foundations.Equiv using (secEq)
    open import Cubical.Data.Int using (isSetℤ)
    open import Cubical.Data.Nat using (snotz)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
    open import Cubical.Algebra.Group.MorphismProperties
    open import HopfStable.PositiveHopf using (degree-basis)

    private
      module J = JamesExact.On 11
      module R = J.Degree 25
      e = R.equivalence (11 , refl)
      back = GroupEquiv→GroupHom (invGroupEquiv e)
      p = π'∘∙Hom 25 J.project
      basis = degree-basis 25
      d = GroupEquiv→GroupHom (invGroupEquiv basis)
      coord = compGroupHom (compGroupHom back p) d
      open IsGroupHom

      abstract
        exact : (a : fst A) → isInKer coord a → isInIm first a
        exact a z = T.map (λ { (b , r) → b , sym (R.realize-bottom b)
          ∙ cong (fst R.realize) r ∙ secEq (fst e) a })
          (R.exact (11 , refl) (fst back a)
            (sym (secEq (fst basis) _) ∙ cong (fst (fst basis)) (z ∙ sym (pres1 (snd d))) ∙ secEq (fst basis) _))

        kernel : (a : fst A) → isInKer coord a → isInKer H a
        kernel a z = T.rec (isSetℤ _ _) (λ { (b , r) →
          cong (fst H) (sym r) ∙ first-invariant b }) (exact a z)

      module Test = RankOneKernel.On A coord H kernel x (λ z → snotz (sym absolute ∙ cong abs z))

    abstract
      lift-zero : (a : fst A) → isInKer H a → isInIm first a
      lift-zero a z = exact a (Test.reflect a z)

open import Cubical.Data.Int using (ℤ; pos; -_; abs→⊎)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Fin.Base using (fzero; fone)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·; rUnitℤ·)
open import StemThree.CyclicCoordinateBound using (modulo; modulo-zero-multiple)
open JamesKernel using (lift-zero)
open import SuspensionComposition using (iterate)

NoOne = (a : fst A) → ¬ fst H a ≡ pos 1
modH = compGroupHom H (modulo 1)
Even = (a : fst A) → isInKer modH a

private
  module U = GroupStr (snd A)
  module Z = GroupStr (snd ℤGroup)
  module F = GroupStr (snd (ℤGroup/ 2))
  open IsGroupHom

  open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
  open import Cubical.Algebra.Group.ZAction using (distrℤ·)
  column : GroupHom ℤGroup A
  column = (_ℤ[ A ]· x) , makeIsGroupHom (distrℤ· A x)

  abstract
    oriented : Σ[ u ∈ ℤ ] fst H (fst column u) ≡ pos 2
    oriented = choose (abs→⊎ _ 2 absolute)
      where
      choose : (fst H x ≡ pos 2) ⊎ (fst H x ≡ - pos 2) →
        Σ[ u ∈ ℤ ] fst H (fst column u) ≡ pos 2
      choose (inl p) = pos 1 , cong (fst H) (U.·IdR x) ∙ p
      choose (inr p) = - pos 1 , presinv (snd (compGroupHom column H)) (pos 1) ∙ cong -_ (cong (fst H) (U.·IdR x) ∙ p)

    fit : (z : ℤ) → isInKer (modulo 1) z →
      Σ[ u ∈ ℤ ] fst H (fst column u) ≡ z
    fit z p = let t = modulo-zero-multiple 1 z p in
      (fst t ℤ[ ℤGroup ]· fst oriented) , homPresℤ· (compGroupHom column H) (fst oriented) (fst t)
      ∙ cong (fst t ℤ[ ℤGroup ]·_) (snd oriented) ∙ sym (ℤ·≡· (fst t) (pos 2)) ∙ snd t

    impossible : NoOne → (a : fst A) → fst modH a ≡ fone → Empty.⊥
    impossible none a p = none (U.inv (fst column (fst z)) U.· a)
      (pres· (snd H) _ a ∙ cong (Z._· fst H a)
        (presinv (snd H) _ ∙ cong Z.inv (snd z)) ∙ cong (Z.inv d Z.·_)
          (sym (sym (Z.·Assoc (fst H a) (Z.inv (pos 1)) (pos 1))
          ∙ cong (fst H a Z.·_) (Z.·InvL (pos 1)) ∙ Z.·IdR _))
        ∙ Z.·Assoc (Z.inv d) d (pos 1) ∙ cong (Z._· pos 1) (Z.·InvL d) ∙ Z.·IdL (pos 1))
      where
      d : ℤ
      d = fst H a Z.· Z.inv (pos 1)
      z : Σ[ u ∈ ℤ ] fst H (fst column u) ≡ d
      z = fit d (pres· (snd (modulo 1)) _ _ ∙ cong₂ F._·_ p (presinv (snd (modulo 1)) (pos 1)) ∙ F.·InvR fone)

abstract
  even : NoOne → Even
  even n a = ℤ/2-elim {A = λ i → fst modH a ≡ i → fst modH a ≡ fzero}
    (λ p → p) (λ p → Empty.rec (impossible n a p)) (fst modH a) refl

  onto : NoOne → isSurjective (iterate 25 12 2)
  onto no y = T.rec T.squash₁ (λ { (a , q) → T.map
    (λ { (b , p) → b , cong (fst W.E) p ∙ pres· (snd W.E) _ a
      ∙ cong (Z'._· fst W.E a) (presinv (snd W.E) _ ∙ cong Z'.inv (W.multiple→kernel _
        T.∣ fst (z a) , refl ∣₁) ∙ sym (Z'.·IdL _) ∙ Z'.·InvR _) ∙ Z'.·IdL _ ∙ q })
    (lift-zero (U.inv (v a) U.· a) (pres· (snd H) _ a ∙ cong (Z._· fst H a)
      (presinv (snd H) (v a) ∙ cong Z.inv (snd (z a))) ∙ Z.·InvL _)) }) (W.suspension-onto y)
    where
    module Z' = GroupStr (snd W.GΣ)
    z : (a : fst A) → Σ[ u ∈ ℤ ] fst H (fst column u) ≡ fst H a
    z a = fit (fst H a) (even no a)
    v : fst A → fst A
    v a = fst column (fst (z a))

import HopfInvariantSection as Sections
module Detect = Sections.Detect H W.E W.square (λ z → snotz (sym absolute ∙ cong abs z)) W.kernel→multiple

-- The kernel of the second suspension consists of multiples of
-- the Whitehead square. No nonzero one is a first suspension.
abstract
  cancel : (x : fst (π'Gr 25 (S₊∙ 13))) → isInKer (iterate 25 12 2) x → isInKer first x
  cancel x q = Detect.distinguishes _ _ (first-invariant x) (IsGroupHom.pres1 (snd H))
    (q ∙ sym (IsGroupHom.pres1 (snd W.E)))
