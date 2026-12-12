{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.Parity where

-- The integral Hopf invariant descends modulo two, independently of
-- a choice of Hopf projection. With a spherical fibre the resulting
-- character fits into a short exact sequence with double suspension.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Int.Base using (pos; -_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
open import Cubical.Data.Sigma.Base using (_×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Exact using (IsExact; im∈ker; ker∈im)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·; rUnitℤ·)
open import StemThree.CyclicCoordinateBound using (modulo; modulo-zero-multiple)
open import StemSeven.Projection using (A; G; D₇; Projection; SphereFibre; module W)
open import StemSeven.Reduction using (module AA; module GG; module ZZ; module SZ; H; H-square)
open import StemSeven.SuspensionZero using (first; first-invariant)
import StemSeven.Reduction as R
import StemSeven.BoundarySuspension as Boundary
import StemSeven.NoHalf as N

private
  module Descent {B C D : Group₀}
    (p : GroupHom B C) (q : GroupHom B D)
    (onto : isSurjective p) (ker : (a : fst B) → isInKer p a → isInKer q a) where
    module B = GroupStr (snd B)
    module C = GroupStr (snd C)
    module D = GroupStr (snd D)
    open IsGroupHom
    difference : {F : Group₀} (h : GroupHom B F) (a b : fst B) →
      fst h (a B.· B.inv b) ≡ GroupStr._·_ (snd F) (fst h a) (GroupStr.inv (snd F) (fst h b))
    difference {F} h a b = pres· (snd h) _ _ ∙ cong (GroupStr._·_ (snd F) (fst h a)) (presinv (snd h) b)
    F : fst C → Type₀
    F c = Σ[ a ∈ fst B ] fst p a ≡ c
    value : (c : fst C) → F c → fst D
    value _ (a , _) = fst q a
    same : (c : fst C) (u v : F c) → value c u ≡ value c v
    same c (a , e) (b , f) = GroupTheory.·CancelR D (D.inv (fst q b))
      (sym (difference q a b) ∙ ker _ (difference p a b ∙ cong (C._· C.inv (fst p b)) (e ∙ sym f)
        ∙ C.·InvR _) ∙ sym (D.·InvR _))
    q' : fst C → fst D
    q' c = T.rec→Set D.is-set (value c) (same c) (onto c)
    commute : (a : fst B) → q' (fst p a) ≡ fst q a
    commute a = cong (T.rec→Set D.is-set (value (fst p a)) (same (fst p a)))
      (T.squash₁ (onto (fst p a)) T.∣ a , refl ∣₁)
    hom : GroupHom C D
    hom .fst = q'
    hom .snd = makeIsGroupHom λ c d → T.rec2 (D.is-set _ _)
      (λ { (a , u) (b , v) →
        cong q' (sym (pres· (snd p) a b ∙ cong₂ C._·_ u v)) ∙ commute (a B.· b)
        ∙ pres· (snd q) a b ∙ cong₂ D._·_ (sym (commute a) ∙ cong q' u)
          (sym (commute b) ∙ cong q' v) }) (onto c) (onto d)

M = ℤGroup/ 2
module MM = GroupStr (snd M)
double : GroupHom D₇ G
double = compGroupHom first W.E

private
  q = compGroupHom H (modulo 1)

  abstract
    kill-square : fst q W.square ≡ fzero
    kill-square = pick H-square
      where
      pick : SZ.Signed (fst H W.square) (pos 2) → fst q W.square ≡ fzero
      pick (inl p) = cong (fst (modulo 1)) p
      pick (inr p) = cong (fst (modulo 1)) p

    kill : (a : fst A) → isInKer W.E a → isInKer q a
    kill a p = T.rec (MM.is-set _ _) (λ { (z , e) →
      cong (fst q) (sym e) ∙ homPresℤ· q W.square z ∙ cong (z ℤ[ M ]·_) kill-square
        ∙ rUnitℤ· M z }) (W.kernel→multiple a p)

    positive : Σ[ u ∈ fst A ] ((fst H u ≡ pos 2) × isInKer W.E u)
    positive = choose H-square
      where
      choose : SZ.Signed (fst H W.square) (pos 2)
        → Σ[ u ∈ fst A ] ((fst H u ≡ pos 2) × isInKer W.E u)
      choose (inl p) = W.square , p , W.square-suspends-to-zero
      choose (inr p) = AA.inv W.square , (IsGroupHom.presinv (snd H) W.square ∙ cong -_ p) ,
        (IsGroupHom.presinv (snd W.E) W.square ∙ cong GG.inv W.square-suspends-to-zero
         ∙ GroupTheory.inv1g G)

  module Q = Descent W.E q W.suspension-onto kill

χ : GroupHom G M
χ = Q.hom

abstract
  parity : (a : fst A) → fst χ (fst W.E a) ≡ fst (modulo 1) (fst H a)
  parity = Q.commute

  vanishes : (d : fst D₇) → fst χ (fst double d) ≡ fzero
  vanishes d = parity (fst first d) ∙ cong (fst (modulo 1)) (first-invariant d)

  twice-zero : (g : fst G) → fst χ (pos 2 ℤ[ G ]· g) ≡ fzero
  twice-zero g = homPresℤ· χ g (pos 2)
    ∙ ℤ/2-elim {A = λ i → pos 2 ℤ[ M ]· i ≡ fzero} refl refl (fst χ g)

  -- Remove the even coordinate without choosing a representative of g.
  normalized : (a : fst A) → isInKer q a →
    Σ[ a' ∈ fst A ] ((fst H a' ≡ pos 0) × (fst W.E a' ≡ fst W.E a))
  normalized a p = (a AA.· AA.inv v) ,
    (IsGroupHom.pres· (snd H) _ _ ∙ cong (fst H a ZZ.·_) (IsGroupHom.presinv (snd H) v
     ∙ cong ZZ.inv Hv) ∙ ZZ.·InvR _) ,
    (IsGroupHom.pres· (snd W.E) _ _ ∙ cong (fst W.E a GG.·_) (IsGroupHom.presinv (snd W.E) v
      ∙ cong GG.inv Ev ∙ GroupTheory.inv1g G) ∙ GG.·IdR _)
    where
    weight : Σ[ t ∈ Cubical.Data.Int.Base.ℤ ] Cubical.Data.Int.Base._·_ t (pos 2) ≡ fst H a
    weight = modulo-zero-multiple 1 (fst H a) p
    v : fst A
    v = fst weight ℤ[ A ]· fst positive
    Hv : fst H v ≡ fst H a
    Hv = homPresℤ· H (fst positive) (fst weight)
      ∙ cong (fst weight ℤ[ ℤGroup ]·_) (fst (snd positive))
      ∙ sym (ℤ·≡· (fst weight) (pos 2)) ∙ snd weight
    Ev : fst W.E v ≡ GG.1g
    Ev = homPresℤ· W.E (fst positive) (fst weight)
      ∙ cong (fst weight ℤ[ G ]·_) (snd (snd positive)) ∙ rUnitℤ· G (fst weight)

module On (f : Projection) (s : SphereFibre f) where
  private
    module O = R.On f s
    module B = Boundary.On f s
    module U = N.On f s

  abstract
    hit : fst χ O.x ≡ fone
    hit = parity O.h ∙ pick O.unit
      where
      pick : SZ.Signed (fst H O.h) (pos 1) → fst q O.h ≡ fone
      pick (inl p) = cong (fst (modulo 1)) p
      pick (inr p) = cong (fst (modulo 1)) p

    onto : isSurjective χ
    onto = ℤ/2-elim {A = λ i → isInIm χ i}
      T.∣ GG.1g , IsGroupHom.pres1 (snd χ) ∣₁ T.∣ O.x , hit ∣₁

    invariant-zero→suspension : (a : fst A) → fst H a ≡ pos 0 → isInIm first a
    invariant-zero→suspension a ha = T.map
      (λ { (t , e) → t , e ∙ O.S.section-unique a ha })
      (U.section-image B.onto (fst O.∂ a))

    mono : isInjective double
    mono d p = B.injective d (cong (fst O.∂)
      (R.Detect.distinguishes _ AA.1g (first-invariant d) (IsGroupHom.pres1 (snd H))
        (p ∙ sym (IsGroupHom.pres1 (snd W.E)))) ∙ IsGroupHom.pres1 (snd O.∂))

    exact : IsExact double χ
    im∈ker (exact g) = T.rec (MM.is-set _ _)
      (λ { (d , e) → cong (fst χ) (sym e) ∙ vanishes d })
    ker∈im (exact g) r = T.rec T.squash₁
      (λ { (a , e) → recover a e (sym (parity a) ∙ cong (fst χ) e ∙ r) }) (W.suspension-onto g)
      where
      recover : (a : fst A) → fst W.E a ≡ g → isInKer q a → isInIm double g
      recover a e p = T.map (λ { (d , u) → d ,
        cong (fst W.E) u ∙ snd (snd (normalized a p)) ∙ e })
        (invariant-zero→suspension (fst (normalized a p)) (fst (snd (normalized a p))))

    doubles : (g : fst G) → isInIm double (pos 2 ℤ[ G ]· g)
    doubles g = ker∈im (exact _) (twice-zero g)
