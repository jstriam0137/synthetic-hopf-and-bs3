{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenSplitting where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fzero≠fone)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import ThirteenJames using (A₉; Stable)
open import ThirteenKernel using (rise; from-nine)
open import ThirteenPresentation using (relation; dies; exact; module Binary)
open import ThirteenRelation using (detect; value)
open import MarkedSixth using (sixth-stem)
open IsGroupHom

-- A section of a homomorphism on the first factor and a surjection
-- onto the second factor combine to give coordinates when the section
-- accounts for the kernel.
module Split {G A B : Group₀} (i : GroupHom A G) (p : GroupHom G A) (q : GroupHom G B)
  (sec : (x : fst A) → fst p (fst i x) ≡ x)
  (onto : isSurjective q)
  (ker : (x : fst G) → isInKer q x ≡ isInIm i x) where
  private
    module X = GroupStr (snd G)
    module V = GroupStr (snd A)
    module Y = GroupStr (snd B)
    span : GroupHom G (DirProd A B)
    fst span x = fst p x , fst q x
    snd span = makeIsGroupHom λ x y → ≡-× (pres· (snd p) x y) (pres· (snd q) x y)

    opaque
      mono : isInjective span
      mono x e = T.rec (X.is-set _ _) (λ { (a , t) → sym t ∙ cong (fst i)
        (sym (sec a) ∙ cong (fst p) t ∙ cong fst e) ∙ pres1 (snd i) })
        (transport (ker x) (cong snd e))

      killed : (a : fst A) → isInKer q (fst i a)
      killed a = transport (sym (ker _)) T.∣ a , refl ∣₁

      cover : isSurjective span
      cover (a , b) = T.map adjust (onto b)
        where
        adjust : (Σ[ x ∈ fst G ] fst q x ≡ b) → Σ[ y ∈ fst G ] fst span y ≡ (a , b)
        adjust (x , t) = fst i u X.· x , ≡-×
          (pres· (snd p) (fst i u) x ∙ cong (V._· fst p x) (sec u)
            ∙ sym (V.·Assoc a _ _) ∙ cong (a V.·_) (V.·InvL _) ∙ V.·IdR _)
          (pres· (snd q) (fst i u) x ∙ cong₂ Y._·_ (killed u) t ∙ Y.·IdL _)
          where
          u : fst A
          u = a V.· V.inv (fst p x)

  chart : GroupEquiv G (DirProd A B)
  chart = BijectionIsoToGroupEquiv (bijIso span mono cover)

C₂ = ℤGroup/ 2
read = compGroupHom detect (GroupEquiv→GroupHom (invGroupEquiv (sixth-stem 7)))
private
  module X = GroupStr (snd A₉)
  opaque
    one : fst read relation ≡ (1 , tt)
    one = cong (invEq (fst (sixth-stem 7))) value ∙ retEq (fst (sixth-stem 7)) (1 , tt)

    sec : (x : fst C₂) → fst read (fst Binary.hom x) ≡ x
    sec (0 , _) = pres1 (snd (compGroupHom Binary.hom read))
    sec (1 , _) = cong (fst read) (X.·IdR relation) ∙ one
    sec (2 , ())

coordinates : GroupEquiv A₉ (DirProd C₂ Stable)
coordinates = Split.chart Binary.hom read rise sec from-nine exact

first : fst (fst coordinates) relation ≡ ((1 , tt) , 1π' 28)
first = ≡-× one dies

projection : (x : fst A₉) → snd (fst (fst coordinates) x) ≡ fst rise x
projection x = refl
