{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenSixBinaryBound where

-- The James invariant misses the μ coordinate. The kernel on
-- four-torsion consists of suspended two-torsion, with at most
-- two possible values by the marked relation on S⁵.

open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)

private module KleinImageBound where
  -- A homomorphism out of a Klein group has at most two values
  -- as soon as one specified nonzero class dies.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties
  open import SplitKernel using (Klein; e₁; e₂)
  open import StemThree.FiniteFamilyBound using (ImageBound)
  open import StemThree.BoundTransfers using (image-two-candidates)
  open IsGroupHom

  private
    module K = GroupStr (snd Klein)
    d = e₁ K.· e₂

    all : {D : fst Klein → Type₀} → D K.1g → D e₁ → D e₂ → D d → (w : fst Klein) → D w
    all {D} p q r s (x , y) = ℤ/2-elim {A = λ i → D (i , y)}
      (ℤ/2-elim {A = λ j → D ((0 , tt) , j)} p r y)
      (ℤ/2-elim {A = λ j → D ((1 , tt) , j)} q s y) x

  module At {G H : Group₀} (f : GroupHom G H) (e : GroupEquiv Klein G) where
    private
      module G = GroupStr (snd G)
      module H = GroupStr (snd H)
      h = compGroupHom (GroupEquiv→GroupHom e) f
      x = fst h
      Cases : fst H → fst Klein → Type₀
      Cases u z = (x z ≡ H.1g) ⊎ (x z ≡ u)

      from : (u : fst H) → Cases u e₁ → Cases u e₂ → Cases u d → ImageBound 2 (fst f)
      from u p q r = image-two-candidates (fst f) H.1g u (λ a → T.∣ Sum.map
        (sym (cong (fst f) (secEq (fst e) a)) ∙_) (sym (cong (fst f) (secEq (fst e) a)) ∙_)
        (all {D = Cases u} (inl (pres1 (snd h))) p q r (invEq (fst e) a)) ∣₁)

      test : fst Klein → Type₀
      test v = ¬ (v ≡ K.1g) → isInKer h v → ImageBound 2 (fst f)

      cover : (v : fst Klein) → test v
      cover = all {D = test} (λ n _ → Empty.rec (n refl))
        (λ _ t → from (x e₂) (inl t) (inr refl) (inr
          (pres· (snd h) e₁ e₂ ∙ cong (H._· x e₂) t ∙ H.·IdL _)))
        (λ _ t → from (x e₁) (inr refl) (inl t) (inr
          (pres· (snd h) e₁ e₂ ∙ cong (x e₁ H.·_) t ∙ H.·IdR _)))
        (λ _ t → from (x e₁) (inr refl) (inr
          (pres· (snd h) e₁ d ∙ cong (x e₁ H.·_) t ∙ H.·IdR _)) (inl t))

    abstract
      bound : (z : fst G) → ¬ (z ≡ G.1g) → isInKer f z → ImageBound 2 (fst f)
      bound z n p = cover (invEq (fst e) z)
        (λ q → n (sym (secEq (fst e) z) ∙ cong (fst (fst e)) q ∙ pres1 (snd e)))
        (cong (fst f) (secEq (fst e) z) ∙ p)

open import Cubical.Foundations.Prelude hiding (Cube; lift)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (≡-×; _×_)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; compGroupHom; makeIsGroupHom)
open import Cubical.Foundations.Isomorphism using (invIso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Morphisms using (Ker; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import StemThree.FiniteFamilyBound
open import StemThree.BoundTransfers using (isomorphism-bound; fin-bound)
open import StemThree.GroupImageBound using (extension; kernel-read)
open import StemThree.TwoPrimaryReadout using (multiply)
open import SplitKernel using (Klein)
open import FourteenOddDouble using (A₅; A₆; E₅; E₆)
open import FourteenthFiveDescent using (H; module On)
open import FourteenFifthBounds using (five)
open import FourteenFifthKernelMark using (up; mark; nonzero; killed)
open import FourteenFifthBinary using (binary)
import FourteenthSixComplete as D
import FourteenthSixAxis as Axis
import SixJames
import SixthBinaryInjection as Injection

import MuClassification as M
open IsGroupHom

module Four = Torsion A₆ (π'-comm 18 {A = S₊∙ 6}) 4
include : GroupHom Four.group A₆
include = fst , makeIsGroupHom λ _ _ → refl
next = compGroupHom include E₆

private
  module A = GroupStr (snd A₆)
  module B = GroupStr (snd Four.group)
  module C = GroupStr (snd A₅)

abstract
  injective : isInjective next
  injective (x , p) e = kerGroup≡ Four.scale
    (sym (snd (inverse 4 3 3 2 refl) A₆ x p)
      ∙ cong (pos 3 ℤ[ A₆ ]·_) (Injection.kernel x e) ∙ rUnitℤ· A₆ (pos 3))

  image : ImageBound 2 (fst up)
  image = KleinImageBound.At.bound up binary mark nonzero killed

  restrict : (z : fst Four.group) → isInIm E₅ (fst z) → isInIm up (fst z)
  restrict (z , p) = T.map λ { (v , t) → (pos 9 ℤ[ A₅ ]· v ,
    sym (multiply A₅ v 2 9) ∙ multiply A₅ v 3 6 ∙ cong (pos 3 ℤ[ A₅ ]·_) (five v)
      ∙ rUnitℤ· A₅ (pos 3)) ,
    homPresℤ· E₅ v (pos 9) ∙ cong (pos 9 ℤ[ A₆ ]·_) t
      ∙ sym (A.·IdR _) ∙ snd (inverse 4 9 1 2 refl) A₆ z p }

module At (h : SixJames.James) (p : SixJames.Agreement h) where
  read = compGroupHom include (H h)
  private
    axis : D.Axis h
    axis = T.∣ Axis.axis , Axis.At.detected h p , Axis.killed ∣₁

    module Along (c : M.Candidate) where
      module Q = D.At.With h p axis c
      value : fst Klein → fst FourteenthFiveDescent.Y
      value (i , j) = Q.read (i , j , (0 , tt))
      plane : ImageBound 4 (fst read)
      plane = image-via (fst read) value (λ z →
        let u = fst Q.coords (fst z) in T.∣ (fst u , fst (snd u)) ,
          cong Q.read (≡-× refl (≡-× refl (sym (Q.plane (fst z)))))
          ∙ secEq (fst Q.e) (fst read z) ∣₁)
        (source-bound value (isomorphism-bound (invIso (Iso-Fin×Fin-Fin· {2} {2})) (fin-bound 4)))

  abstract
    plane : ImageBound 4 (fst read)
    plane = T.rec (isPropImageBound _ _) Along.plane M.exists

    bound : Bound 8 (fst Four.group)
    bound = extension idGroupHom read {m = 4} {n = 2} plane small
      where
      small : ImageBound 2 (kernel-read idGroupHom read)
      small l f = T.map (λ { (t , q) → t , λ i j r → kerGroup≡ Four.scale (q i j r) })
        (image-via (kernel-read include read) (fst up) (λ { (x , e) →
          restrict x (On.exact h p (fst x) e) }) image l f)

abstract
  bound : Bound 8 (fst Four.group)
  bound = T.rec (isPropBound _ _) (λ { (h , p) → At.bound h p }) SixJames.extension
