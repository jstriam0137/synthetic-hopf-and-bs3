{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventhRimObstruction where

-- A primitive rim value cannot become a suspension on S⁷.
-- First read the normalized rim supplied by the James counit.
-- Covering the relative group away from two makes the result
-- independent of the chosen axis and of the lift.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import StemSeven.TorsionTransfer using (inverse)
open import SixthRimBase using (module M)
import StemSeven.EtaPre as Pre

private module SeventhProductDescent where
  -- A detector on π₂₄(J₂(S⁶)) with values killed by three descends
  -- through realization if it kills products π₁₇(J₂(S⁶)) ∘ Eπ₂₃(S¹⁶).
  open import Cubical.Foundations.Isomorphism using (isoFunInjective)
  open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc)
  open import Cubical.Homotopy.Connected using (isConnectedSubtr)
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer; isSurjective)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
  open import StableStems.Range using (module Stem)
  open import FibreCohomology using (down)
  open import LoopDetection using (Mod)
  open import RelativeMultiple using (Divisible; Killed)
  open import ThreeByThree using (Period)
  open import HopfKernel.AttachmentKernel using (post-injective)
  open import SeventhCubicInvariant using (James; Agreement; exists)
  import SeventhCubicFibre as Bridge
  import CubicProductDescent
  import MultipleDetection
  open IsGroupHom

  J₂ = π'Gr 23 M.stage
  module V = M.InDegree 23 using (adj; realize)
  K = π'Gr 22 (S₊∙ 16)
  Z₀ = S₊∙ 23 →∙ S₊∙ 16

  private
    e = compGroupEquiv (Stem.step 7 7) (compGroupEquiv (Stem.step 7 8) (Stem.step 7 9))

    abstract
      bound : {X : Pointed₀} (r s : ℕ) → r + s ≡ 27 → Mod 3 X 27 → Mod 3 X s
      bound {X} zero s p a = subst (Mod 3 X) (sym p) a
      bound {X} (suc r) s p a A t = down A s (bound {X} r (suc s) (+-suc r s ∙ p) a A t)

      to-kernel : (x : fst J₂) → isInKer V.realize x → isInKer (π'∘∙Hom 23 M.read) x
      to-kernel x r = isoFunInjective (fst V.adj) (fst (π'∘∙Hom 23 M.read) x)
        (1π' 24) (r ∙ sym (pres1 (snd V.adj)))

  module By (finite : Killed 240 K) {Z : Group₀} (f : GroupHom J₂ Z)
    (small : (x : fst J₂) → Period 3 Z (fst f x))
    (products : (z : Z₀) (u : π' 17 M.stage) → isInKer f (fst (Pre.With.At.by z M.stage) u)) where
    private
      module C = GroupStr (snd Z)
      module On (h : James) (a : Agreement h) (s : Bridge.Over h) (t : Bridge.On.Base h a s) where
        module B = Bridge.On.By h a s t
        module A = Bridge.At h a s

        module Q = B.Q
        module D = MultipleDetection.By.On 3 Q.fib (isConnectedSubtr 4 1 (A.covers (pt B.F.fib)))
          using (module L; vanishing)
        module P = CubicProductDescent.Degree 15 20 h B.j using (module By; E)

        abstract
          triple : isSurjective P.E
          triple x = T.∣ invEq (fst e) x , secEq (fst e) x ∣₁

          divide : Divisible 3 (π'Gr 15 Q.fib)
          divide = D.L.At.divide 13
            (D.vanishing 13 (bound {Q.fib} 11 16 refl (A.full (pt B.F.fib))))

          onto : isSurjective (Q.B→fib 15)
          onto x = Q.Ker-fib→A⊂Im-B→fib 15 x (post-injective 15 M.read M.read-connected (fst (Q.fib→A 15) x)
            (sym (B.same 15 (fst (Q.fib→A 15) x)) ∙ cong (fst (B.F.fib→A 15))
              (Q.Im-fib→A⊂Ker-A→B 15 (fst (Q.fib→A 15) x) T.∣ x , refl ∣₁)
              ∙ pres1 (snd (B.F.fib→A 15))))

        module R = P.By (B.J.divides-full 20 3 refl) triple 80 3 (inverse 3 80 2 53 refl)
          (CubicProductDescent.Cokernel.adjust B.j 15 onto 3 divide) finite f small products
          using (descend)
        abstract
          test : (x : fst J₂) → isInKer V.realize x → isInKer f x
          test x k = R.descend x (B.same 23 x ∙ to-kernel x k)

    abstract
      descend : (x : fst J₂) → isInKer V.realize x → isInKer f x
      descend x k = T.rec (C.is-set _ _) (λ { (h , a) → T.rec (C.is-set _ _)
        (λ { (s , t) → On.test h a s t x k }) (Bridge.On.marked h a) }) exists

open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Susp using (north)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send)
open import ChosenCharts using (C)
open import SixthRimSection using (H; p; j)
open import SixthRimReadout using (F; K; D)
open IsGroupHom

open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Data.Nat using (ℕ)
import Cubical.Data.Empty as Empty
open import StableStems.Range using (module Stem)
open import RelativeMultiple using (Killed)
open import PrimaryVanishing using (Free)
open import SphereImageCover using (Covers)
open import SixthTernaryRim using (J₂; L; Axis; shift)
import SixthTernaryRim
import SixthRimSection
import SixthRimPrimitive as Bottom

import TernaryRelativeImage
import PrimaryHeight

module R = M.InDegree 23
G = π'Gr 24 (S₊∙ 7)
E₆ = suspMapπ'Hom {A = S₊∙ 6} 23
r = R.realize
i = M.Q.A→B 23
U = π'Gr 22 (S₊∙ 6)
V = π'Gr 23 (S₊∙ 6)
Marked = Covers {X = M.Q.fib} {d = 15} 22 32
Primitive : fst K → Type₀
Primitive w = (z : fst K) → ¬ (w ≡ pos 3 ℤ[ K ]· z)

module Given
  (δ : GroupHom J₂ F) (δ₀ : GroupHom L H)
  (natural : (a : S₊∙ 22 →∙ S₊∙ 15) (x : fst L) →
    fst δ (fst (Pre.With.At.by (suspMap 21 a) M.stage) x)
    ≡ fst (Pre.With.At.by a M.Q.fib) (fst δ₀ x))
  (zero : (x : fst L) → isInKer p (fst δ₀ x))

  (killed : (x : fst V) → isInKer δ (fst i x))
  (next : (z : fst F) → isInKer (M.Q.fib→A 22) z → isInIm δ z)
  (low : isContr (π' 15 (S₊∙ 11))) (high : isContr (π' 16 (S₊∙ 11)))
  (e₀ : GroupEquiv Bottom.A Bottom.G) (small : Killed 24 Bottom.B)
  (e : GroupEquiv (C 240) K) (free : Free 3 U) where
  module A = Chart 239 K e
  module J = SixthRimSection.Given low high
  private
    module B = GroupStr (snd J₂)
    module C = GroupStr (snd D)
    module W = GroupStr (snd G)
    step = snd (fst (Stem.step 7 7))

    abstract
      onto : isSurjective shift
      onto x = let t = fst (Stem.step 7 6) in T.∣ invEq t x , secEq t x ∣₁

      generates : (x : fst K) → Σ[ n ∈ ℕ ] pos n ℤ[ K ]· A.generator ≡ x
      generates x = fst (invEq (fst e) x) , A.generates x

      lifts : (v : Axis) (z : fst K) → isInIm δ (fst (π'∘∙Hom 22 v) (pos 80 ℤ[ K ]· z))
      lifts v z = next _ (free _ (send {n = 3} (compGroupHom (π'∘∙Hom 22 v) (M.Q.fib→A 22))
        _ (sym (multiply K z 3 80) ∙ A.period z)))

    module On (g : Axis) (s : SixthRimSection.Marked (j ∘∙ g)) where
      section = J.section g s
      module T₀ = SixthTernaryRim.Given δ δ₀ natural zero (Bottom.At.divide low high e₀ small)
        e step onto (funExt⁻ section north) using (axis; f; products; small; test; α)
      open T₀ using (f; test; α)
      module P = SeventhProductDescent.By A.period f T₀.small T₀.products using (descend)

      abstract
        image : (x : fst J₂) → isInKer δ x → isInKer f x
        image x t = cong (fst test) t ∙ pres1 (snd test)

        bottom : (x : fst J₂) → isInIm E₆ (fst r x) → isInKer f x
        bottom x = T.rec (C.is-set _ _) λ { (a , t) →
          sym (C.·IdR _) ∙ cong (fst f x C.·_) (sym (presinv (snd f) (fst i a)
            ∙ cong C.inv (image _ (killed a)) ∙ GroupTheory.inv1g D))
            ∙ sym (pres· (snd f) x (B.inv (fst i a)))
            ∙ P.descend _ (pres· (snd r) x (B.inv (fst i a)) ∙ cong (fst r x W.·_)
              (presinv (snd r) (fst i a) ∙ cong W.inv (R.realize-bottom a ∙ t)) ∙ W.·InvR _) }

        detects : (v : Axis) → Marked v → (w : fst K) → Primitive w →
          (x : fst J₂) → fst δ x ≡ fst (π'∘∙Hom 22 v) w → ¬ isInKer f x
        detects v cov w prim x e' h = T.rec Empty.isProp⊥ (λ { (y , t) →
          T₀.axis g section (cong (fst test) (sym t) ∙ L₀.From.vanish w prim x e' h y) })
          (lifts g A.generator)
          where
          module L₀ = TernaryRelativeImage.At δ (π'∘∙Hom 22 v) (π'-comm 21 {A = S₊∙ 16})
            A.generator generates 32 80 (inverse 3 32 2 21 refl) (inverse 3 80 2 53 refl)
            cov (lifts v) f T₀.small image

  abstract
    outside : (v : Axis) → Marked v → (w : fst K) → Primitive w →
      (x : fst J₂) → fst δ x ≡ fst (π'∘∙Hom 22 v) w → ¬ isInIm E₆ (fst r x)
    outside v cov w prim x t u = T.rec Empty.isProp⊥ (λ { (g , s) →
      On.detects g s v cov w prim x t (On.bottom g s x u) }) J.marked

  abstract
    outside-scaled : (k : ℕ) → StemSeven.TorsionTransfer.Inverse 3 k →
      (v : Axis) → Marked v → (w : fst K) → Primitive w →
      (x : fst J₂) → fst δ x ≡ fst (π'∘∙Hom 22 v) w → ¬ isInIm E₆ (pos k ℤ[ G ]· fst r x)
    outside-scaled k unit v cov w prim x t u = T.rec Empty.isProp⊥ test J.marked
      where
      test : Σ[ g ∈ Axis ] SixthRimSection.Marked (j ∘∙ g) → Empty.⊥
      test (g , s) = On.detects g s v cov w prim x t (PrimaryHeight.cancel {D} 3 k unit _
        (T₁.small x) (sym (homPresℤ· T₁.f x (pos k)) ∙ On.bottom g s _
          (subst (isInIm E₆) (sym (homPresℤ· r x (pos k))) u)))
        where
        module T₁ = On.T₀ g s
