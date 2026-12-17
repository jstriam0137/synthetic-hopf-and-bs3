{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CyclicDetection where

-- A single change of coefficients suffices for the entire image of a
-- homomorphism, since we choose it before evaluating the map on π.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Nat using (ℕ; suc; zero)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.Group.Base
  using (πGr; π'Gr; π-comm; π'Gr≅πGr; GrIso-πΩ-π)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroupStr; AbGroup→Group)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupIso→GroupHom; invGroupIso)
open import FibreCohomology using (Acyclic; loop-space; down)
open import SixFibreDetection using (All)
import FirstDetection

open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.HLevels using (isOfHLevelPath)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (ΩEM₁Iso; inducedFun-EM₁; EM→ΩEM+1-hom)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_; cong₂+₁)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.EilenbergMacLane1 as B
import TripleEM
import CyclicRestriction
open import Cubical.Algebra.AbGroup.Base using (AbGroupHom)
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (inducedFun-EM)

private
  open IsGroupHom
  bottom : (n : ℕ) (X : Pointed₀) → All X (suc n) → All X 1
  bottom zero X a = a
  bottom (suc n) X a = bottom n X (λ A → down A (suc n) (a A))

  module Step (X : Pointed₀) (c : isConnected 3 (typ X)) where
    private
      shift = GrIso-πΩ-π {A = X} 0
      module G = GroupStr (snd (πGr 0 (Ω X)))
      ab : (x y : fst (πGr 0 (Ω X))) → x G.· y ≡ y G.· x
      ab x y = isoFunInjective (fst shift) _ _
        (pres· (snd shift) x y ∙ π-comm 0 {A = X} _ _ ∙ sym (pres· (snd shift) y x))

    connected : (n : ℕ) → All (Ω X) (suc n) → isConnected 3 (typ (Ω X))
    connected n a = FirstDetection.On.detect (Ω X) (isConnectedPath 2 c _ _)
      ab (bottom n (Ω X) a _)

module With (A : AbGroup ℓ-zero) (I : Type₀) (C : I → AbGroup ℓ-zero)
  (q : (i : I) → AbGroupHom A (C i)) where
  private
    D = AbGroup→Group A
    module R = CyclicRestriction.On A I C q

    Killed : {G : Cubical.Algebra.Group.Base.Group₀} → GroupHom G D → Type₀
    Killed {G} f = T.∥ Σ[ i ∈ I ] ((x : fst G) → isInKer (q i) (fst f x)) ∥₁

    first : (X : Pointed₀) (c : isConnected 2 (typ X)) → R.At.Bound 1 X →
      (f : GroupHom (πGr 0 X) D) → Killed f
    first X c h f = T.map (λ { (i , t) → i , Finish.zero-map i t })
      (h (λ _ → read b) (λ z → read (unit z)) refl)
      where
      open FirstDetection.On X c using (G; P; b; unit; realize; presentation)
      read : P → B.EM₁ D
      read t = inducedFun-EM₁ f (invEq presentation t)
      module Finish (i : I) (t : (λ _ → inducedFun-EM (q i) 1 (read b)) ≡
          (λ z → inducedFun-EM (q i) 1 (read (unit z)))) where
        H = AbGroup→Group (C i)
        iso = ΩEM₁Iso H
        induced : B.EM₁ G → B.EM₁ H
        induced z = inducedFun-EM (q i) 1 (inducedFun-EM₁ f z)
        eq : (λ _ → inducedFun-EM (q i) 1 (read b)) ≡ induced
        eq = funExt λ y → Tr.elim {B = λ z → inducedFun-EM (q i) 1 (read b) ≡ inducedFun-EM (q i) 1 (read z)}
          (λ _ → isOfHLevelPath 3 B.emsquash _ _) (funExt⁻ t) (realize y)
          ∙ cong induced (retEq presentation y)
        zero-map : (x : fst G) → isInKer (q i) (fst f x)
        zero-map x = sym (Iso.sec iso _) ∙ cong (Iso.fun iso)
          (killed ∙ sym (B.emloop-1g H)) ∙ Iso.sec iso _
          where
          killed : cong induced (B.emloop {Group = G} x) ≡ refl
          killed = subst (λ u → cong u (B.emloop {Group = G} x) ≡ refl) eq refl

    loops : (n : ℕ) (X : Pointed₀) → isConnected 3 (typ X) → All X n →
      R.At.Bound (suc n) X → (f : GroupHom (πGr n X) D) → Killed f
    loops zero X c _ p f = first X (isConnectedSubtr 2 1 c) p f
    loops (suc zero) X c b p f = T.map (λ { (i , d) → i , λ x →
      cong (λ z → fst (q i) (fst f z)) (sym (Iso.sec (fst t) x)) ∙ d (Iso.inv (fst t) x) })
      (first (Ω X) (isConnectedPath 2 c _ _) (R.At.loop-space 1 X c b p)
        (compGroupHom (GroupIso→GroupHom t) f))
      where t = GrIso-πΩ-π {A = X} 0
    loops (suc (suc n)) X c b p f = T.map (λ { (i , d) → i , λ x →
      cong (λ z → fst (q i) (fst f z)) (sym (Iso.sec (fst t) x)) ∙ d (Iso.inv (fst t) x) })
      (loops (suc n) (Ω X) (Step.connected X c n a) a (R.At.loop-space (suc (suc n)) X c b p)
        (compGroupHom (GroupIso→GroupHom t) f))
      where
      t = GrIso-πΩ-π {A = X} (suc n)
      a : All (Ω X) (suc n)
      a B = loop-space X c B (suc n) (b B)

  abstract
    annihilate : (n : ℕ) (X : Pointed₀) → isConnected 3 (typ X) → All X n →
      R.At.Bound (suc n) X → (f : GroupHom (π'Gr n X) D) → Killed f
    annihilate n X c b p f = T.map (λ { (i , d) → i , λ x →
      cong (λ z → fst (q i) (fst f z)) (sym (Iso.ret (fst (π'Gr≅πGr n X)) x))
      ∙ d (Iso.fun (fst (π'Gr≅πGr n X)) x) })
      (loops n X c b p (compGroupHom (GroupIso→GroupHom (invGroupIso (π'Gr≅πGr n X))) f))
