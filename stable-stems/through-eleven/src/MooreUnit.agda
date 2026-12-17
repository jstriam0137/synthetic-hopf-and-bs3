{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreUnit where

private
  module LoopMultiples where
    -- Evaluate the pointwise power of a suspension unit on all spheres.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
    open import Cubical.Foundations.GroupoidLaws using (rUnit)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Nat using (ℕ; suc; zero)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.HITs.Sn using (S₊; S₊∙)
    open import Cubical.HITs.Susp using (Susp∙)
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.Homotopy.Group.Base using (π'Gr)
    open import Cubical.Homotopy.Group.SuspensionMap using (hom-botᵣ⁻; botᵣIso)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import BoundaryLift using (pinchMultiple; pinchMultiple-class)
    open import SevenFibreHopf using (module Adj)
    open ST using (∣_∣₂)

    module At (X : Pointed₀) where
      Y = Susp∙ (typ X)
      L = Ω Y

      power : ℕ → typ L → typ L
      power zero x = refl
      power (suc k) x = x ∙ power k x

      private
        unit : (k : ℕ) → power k refl ≡ refl
        unit zero = refl
        unit (suc k) = cong (refl ∙_) (unit k) ∙ sym (rUnit refl)

      multiply : ℕ → L →∙ L
      multiply k = power k , unit k

      module AtSphere (n : ℕ) (g : S₊∙ (suc n) →∙ L) where
        private
          module A = Adj X n
          a = botᵣIso {A = X} (suc n)
          f = Iso.fun a g
          read : (k : ℕ) (x : S₊ (suc n)) → fst (Iso.inv a (pinchMultiple k f)) x ≡ power k (fst g x)
          read zero x i = doubleCompPath-filler refl refl refl (~ i)
          read (suc k) x = cong (λ z → fst z x) (hom-botᵣ⁻ {A = X} (suc n) f (pinchMultiple k f))
            ∙ cong₂ _∙_ (cong (λ z → fst z x) (Iso.ret a g)) (read k x)

        abstract
          formula : (k : ℕ) → pos k ℤ[ π'Gr n L ]· ∣ g ∣₂ ≡ ∣ multiply k ∘∙ g ∣₂
          formula k = cong (pos k ℤ[ π'Gr n L ]·_) (cong ∣_∣₂ (sym (Iso.ret a g)))
            ∙ sym (homPresℤ· A.down ∣ f ∣₂ (pos k))
            ∙ cong (fst A.down) (pinchMultiple-class (suc n) k f)
            ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt (read k)))

-- The triple suspension unit factors across the top sphere.  The
-- factor vanishes when π₁₄ M does, by Freudenthal at M.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (north; south; merid; toSuspPointed)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnectedFunSubtr)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import HopfKernel.AttachmentKernel using (post-surjective; post-injective)
open import HigherStems.ScalarComposition using (source-degree)
open import StemThree.TwoPrimaryReadout using (multiply)
open import MooreThirteen using (d; M; inc; q; killed; connected; Z)
open ST using (∣_∣₂)
open IsGroupHom

private
  module A = LoopMultiples.At M
  open A using (L)
  unit = toSuspPointed M
  triple = A.multiply 3
  f = triple ∘∙ unit
  u : (n : ℕ) → _
  u n = π'∘∙Hom n unit
  conn = isConnectedσ 12 {A = M} connected

  abstract
    bottom : ∣ f ∘∙ inc ∣₂ ≡ 1π' 13
    bottom = cong ∣_∣₂ (∘∙-assoc triple unit inc)
      ∙ sym (A.AtSphere.formula 12 (unit ∘∙ inc) 3)
      ∙ sym (homPresℤ· (u 12) ∣ inc ∣₂ (pos 3))
      ∙ cong (fst (u 12)) (sym (source-degree 12 3 inc) ∙ killed)
      ∙ pres1 (snd (u 12))

  module Factor (p : f ∘∙ inc ≡ const∙ (S₊∙ 13) L) where
    out : S₊∙ 14 →∙ L
    fst out north = fst f (P.inl tt)
    fst out south = refl
    fst out (merid x i) = (cong (fst f) (P.push x) ∙ (λ j → fst (p j) (fst d x))) i
    snd out = snd f

    edge : (x : typ M) → fst f x ≡ fst out (fst q x)
    edge (P.inl _) = refl
    edge (P.inr x) j = fst (p j) x
    edge (P.push a i) j = compPath-filler (cong (fst f) (P.push a)) (λ k → fst (p k) (fst d a)) j i

module With (fourteen : (x : fst (π'Gr 13 M)) → x ≡ 1π' 14) where
  private
    abstract
      vanishes : (v : S₊∙ 14 →∙ L) → ∣ v ∣₂ ≡ 1π' 14
      vanishes v = T.rec (ST.squash₂ _ _) (λ { (y , t) → sym t
          ∙ cong (fst (u 13)) (fourteen y) ∙ pres1 (snd (u 13)) })
        (post-surjective 13 unit (isConnectedFunSubtr 15 11 _ conn) ∣ v ∣₂)

      null : T.∥ ((x : typ M) → fst f x ≡ refl) ∥₁
      null = T.rec T.squash₁ (λ p →
        T.map (λ z x → Factor.edge p x ∙ cong (λ g → fst g (fst q x)) z)
          (Iso.fun (ST.PathIdTrunc₀Iso {a = Factor.out p} {b = const∙ (S₊∙ 14) L})
            (vanishes (Factor.out p))))
        (Iso.fun (ST.PathIdTrunc₀Iso {a = f ∘∙ inc} {b = const∙ (S₊∙ 13) L}) bottom)

  abstract
    period : (x : fst Z) → pos 3 ℤ[ Z ]· x ≡ 1π' 24
    period = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      post-injective 23 unit conn (pos 3 ℤ[ Z ]· ∣ g ∣₂)
        (homPresℤ· (u 23) ∣ g ∣₂ (pos 3) ∙ A.AtSphere.formula 23 (unit ∘∙ g) 3
        ∙ T.rec (ST.squash₂ _ _) (λ h → cong ∣_∣₂
          (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt (h ∘ fst g)))) null)

    six : (x : fst Z) → pos 6 ℤ[ Z ]· x ≡ 1π' 24
    six x = multiply Z x 2 3 ∙ cong (pos 2 ℤ[ Z ]·_) (period x) ∙ rUnitℤ· Z (pos 2)
