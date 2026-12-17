{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesTwoQuaternion where

private
  module SuspendedLift where
    -- A section over the suspension of g follows if all pointed maps
    -- into the homotopy fibre kill g. This version computes the boundary
    -- with transport along meridians, independently of LES conventions.
    open import Cubical.Foundations.Prelude hiding (lift)
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Pointed.Homogeneous
    open import Cubical.Foundations.Equiv using (fiber)
    open import Cubical.Foundations.Transport
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Nat using (ℕ; suc)
    open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
    open import Cubical.HITs.Susp using (north; south; merid)
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Group.Base using (1π'; π'∘∙Hom)
    open import Cubical.Homotopy.Group.LES using (module π'LES)
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
    open import Cubical.Algebra.Group.Morphisms using (isInIm)
    import StemSeven.EtaPre as Pre

    module For {A B : Pointed₀} (h : A →∙ B) (hom : isHomogeneous B)
      (m n : ℕ) (g : S₊∙ (suc m) →∙ S₊∙ (suc n)) (z : S₊∙ (suc (suc n)) →∙ B) where
      module L = π'LES h
      private
        P : typ B → Type₀
        P = fiber (fst h)
        t = snd z
        a = subst⁻ P t (pt L.fib)
        p : (x : S₊ (suc n)) → fst z north ≡ fst z south
        p x = cong (fst z) (merid x)
        q = p (pt (S₊∙ (suc n)))
        b = subst P q a

        d : S₊∙ (suc n) →∙ L.fib
        fst d x = subst P t (subst⁻ P q (subst P (p x) a))
        snd d = cong (subst P t) (subst⁻Subst P q a) ∙ substSubst⁻ P t (pt L.fib)

        module Build (e : d ∘∙ g ≡ const∙ _ _) where
          over : (x : S₊ (suc m)) → subst P (p (fst g x)) a ≡ b
          over x = sym (substSubst⁻ P q _)
            ∙ cong (subst P q) (sym (subst⁻Subst P t _)
              ∙ cong (subst⁻ P t) (cong (λ f → fst f x) e))

          s : (y : S₊ (suc (suc m))) → P (fst z (fst (Pre.With.straight g) y))
          s north = a
          s south = b
          s (merid x i) = toPathP {A = λ j → P (p (fst g x) j)} (over x) i

          u : S₊∙ (suc (suc m)) →∙ A
          u = (λ y → fst (s y)) , (λ i → fst (subst⁻-filler P t (pt L.fib) (~ i)))

          equation : h ∘∙ u ≡ z ∘∙ suspMap m g
          equation = →∙Homogeneous≡ hom (funExt λ y → snd (s y)) ∙ cong (z ∘∙_) (Pre.With.to-normal g)

      abstract
        lift : ((v : S₊∙ (suc n) →∙ L.fib) → ST.∣ v ∘∙ g ∣₂ ≡ 1π' (suc m)) →
          isInIm (π'∘∙Hom (suc m) h) ST.∣ z ∘∙ suspMap m g ∣₂
        lift zero = T.map (λ e → ST.∣ Build.u e ∣₂ , cong ST.∣_∣₂ (Build.equation e))
          (Iso.fun ST.PathIdTrunc₀Iso (zero d))

-- The marked sixth-stem class lifts after any map from S⁷ into ΩS⁵.
-- Its obstruction factors through π₉ of the James fibre, killed
-- by 15, whereas the sixth stem is killed by 2.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom; isInIm; isSurjective; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupIso→GroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.JamesJoin using (up)
open import UnstableClient using (ten-three; twelve-six)
open import NineGeometric using (adj)
open import SevenFibreHopf using (module Adj)
import StemSeven.EtaPre as Pre
import LowClassification
import JamesTest
import FiveCoextensionNu as Square

open IsGroupHom
private
  module A = Adj (S₊∙ 2) 9
  module B = Adj (S₊∙ 4) 9
  module Fifteen = Chart 14 (π'Gr 8 (Ω (S₊∙ 3)))
    (compGroupEquiv ten-three (GroupIso→GroupEquiv (adj 8 1)))
  module Two = Chart 1 (π'Gr 11 (S₊∙ 6)) twelve-six

module On (h : JamesTest.James) (p : JamesTest.Agreement h) where
  module F = π'LES h
  X = F.fib
  D = π'Gr 8 X
  G = π'Gr 11 X
  private
    e : fst (π'Gr 10 (S₊∙ 3)) ≃ fst (π'Gr 10 (S₊∙ 5))
    e = fst (JamesTest.On.H h p) , LowClassification.James.equivalence h p
    post = F.fib→A 8

    abstract
      onto : isSurjective (F.A→B 9)
      onto x = T.∣ fst A.down (invEq e (fst B.up x)) ,
        sym (Iso.ret (fst B.adj) (fst (F.A→B 9) (fst A.down (invEq e (fst B.up x)))))
        ∙ cong (fst B.down) (secEq e (fst B.up x))
        ∙ Iso.ret (fst B.adj) x ∣₁

      mono : isInjective post
      mono y r = T.rec (ST.squash₂ _ _) (λ { (v , t) → sym t
        ∙ F.Im-A→B⊂Ker-B→fib 8 v (onto v) }) (F.Ker-fib→A⊂Im-B→fib 8 y r)

  abstract
    odd : (y : fst D) → pos 15 ℤ[ D ]· y ≡ 1π' 9
    odd y = mono (pos 15 ℤ[ D ]· y) (homPresℤ· post y (pos 15) ∙ Fifteen.period (fst post y))

  module For (f : S₊ 8 → S₊ 5) where
    module Q = Square.For f
    private
      u : S₊∙ 9 →∙ S₊∙ 6
      u = up 1 f , refl
      v : S₊∙ 11 →∙ S₊∙ 8
      v = up 3 f , refl
      pre = Pre.With.At.by v X

      written : Q.β ≡ u ∘∙ suspMap 10 v
      written = ΣPathP (refl , rUnit refl) ∙ cong (u ∘∙_) (Pre.With.to-normal v)

    abstract
      null : (z : S₊∙ 6 →∙ X) → ST.∣ z ∘∙ Q.β ∣₂ ≡ 1π' 12
      null z = sym (snd (inverse 2 15 1 7 refl) G x two)
        ∙ cong (pos 1 ℤ[ G ]·_) fifteen ∙ rUnitℤ· G (pos 1)
        where
        x : fst G
        x = ST.∣ z ∘∙ Q.β ∣₂
        post-z : GroupHom (π'Gr 11 (S₊∙ 6)) G
        post-z = π'∘∙Hom 11 z
        two : pos 2 ℤ[ G ]· x ≡ 1π' 12
        two = sym (homPresℤ· post-z ST.∣ Q.β ∣₂ (pos 2))
          ∙ cong (fst post-z) (Two.period ST.∣ Q.β ∣₂) ∙ pres1 (snd post-z)
        fifteen : pos 15 ℤ[ G ]· x ≡ 1π' 12
        fifteen = cong (pos 15 ℤ[ G ]·_) (cong ST.∣_∣₂
            (cong (z ∘∙_) written ∙ sym (∘∙-assoc z u (suspMap 10 v))))
          ∙ sym (homPresℤ· pre ST.∣ z ∘∙ u ∣₂ (pos 15))
          ∙ cong (fst pre) (odd ST.∣ z ∘∙ u ∣₂) ∙ pres1 (snd pre)

      hits : (z : S₊∙ 7 →∙ Ω (S₊∙ 5)) → isInIm (F.A→B 12) ST.∣ z ∘∙ Q.a ∣₂
      hits z = SuspendedLift.For.lift h (isHomogeneousPath _ _) 11 5 Q.β z null
