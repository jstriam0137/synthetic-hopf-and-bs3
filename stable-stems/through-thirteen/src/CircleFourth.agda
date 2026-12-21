{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CircleFourth where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; ·-identityʳ; ·-comm; _∸_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; idGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound
open import StemThree.GroupImageBound using (extension-from-lift)
open import StemThree.TwoPrimaryReadout using (multiply)
open IsGroupHom

-- Stabilization on S⁴ has a second summand from the Hopf fibration.
-- In the cone of ν it vanishes, with no change to the S³ bound.
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import StemSeven.FourthStem using (q)
open import UnstableClient using (quaternionic)
open import SuspensionComposition using (iterate; module Post)
open import NuConeExact using (bottom; Cone)
open import ThirteenJames using (Stable)
import ThirteenCells
import CircleStableImage as S
import CircleInvolutions as B

G = π'Gr 16 (S₊∙ 4)
E = iterate 16 3 11
test = compGroupHom E bottom
low = compGroupHom S.E bottom
post = π'∘∙Hom 16 q
e = fst (quaternionic 15)
project : fst G → fst S.G
project x = snd (invEq e x)

private module C = GroupStr (snd Cone)
abstract
  killed : (x : π' 17 (S₊∙ 7)) → isInKer test (fst post x)
  killed x = cong (fst bottom) (Post.natural 16 6 3 q 11 x)
    ∙ ThirteenCells.composite (fst (iterate 16 6 11) x)

  compare : (x : fst G) → fst test x ≡ fst low (project x)
  compare x = let v , u = invEq e x in
    cong (fst test) (sym (secEq e x)) ∙ pres· (snd test) (fst post v) (fst (iterate 15 2 1) u)
      ∙ cong (C._· fst low u) (killed v) ∙ C.·IdL _

  image : ImageBound 4608 (fst test)
  image = image-via (fst test) (fst low) (λ x → T.∣ project x , sym (compare x) ∣₁) S.into-cone

  multiples : ImageBound 512 ((pos 9 ℤ[ Cone ]·_) ∘ fst test)
  multiples = image-via _ (fst bottom ∘ (pos 9 ℤ[ Stable ]·_) ∘ fst S.E)
    (λ x → T.∣ project x , homPresℤ· bottom (fst S.E (project x)) (pos 9)
      ∙ cong (pos 9 ℤ[ Cone ]·_) (sym (compare x)) ∣₁)
    (image-postcompose ((pos 9 ℤ[ Stable ]·_) ∘ fst S.E) (fst bottom) B.image)

open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Data.Sigma using (Σ≡Prop; _×_)

Classes = Σ[ x ∈ fst Cone ] (pos 2 ℤ[ Cone ]· x ≡ C.1g) × isInIm test x

abstract
  involutions : Bound 512 Classes
  involutions l u = T.map (λ { (lab , p) → lab , λ i j h →
    Σ≡Prop (λ _ → isProp× (C.is-set _ _) T.squash₁) (cong fst (p i j h)) })
    (B.ConeImage.bound l (promote ∘ u))
    where
    promote : Classes → B.ConeImage.X
    promote (x , t , m) = x , t , T.map (λ { (v , e) → project v , sym (compare v) ∙ e }) m
