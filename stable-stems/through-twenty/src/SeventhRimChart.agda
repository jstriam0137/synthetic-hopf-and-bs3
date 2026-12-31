{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventhRimChart where

-- With the rim separated, only the double suspension from S⁵
-- remains to distinguish a line from a plane. In either case
-- the 3-primary component has exponent three.

open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import ChosenCharts using (C; _⊕_)
open import PrimeTransfer using (Reduced)

private module TernarySummand where
  -- A marked class of order three outside a given image determines
  -- a splitting as soon as the two parts span the nine-torsion.
  open import Cubical.Foundations.Prelude hiding (lift)
  open import Cubical.Data.Nat using (ℕ)
  open import Cubical.Data.Sigma using (≡-×)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.MorphismProperties
  open import StemSeven.TorsionTransfer using (Comm; module Torsion)
  open import StemSeven.JamesResidual using (module Cokernel)
  open import StemThree.CyclicPower using (module Generated)
  open import PrimaryHeight using (powers)
  open import CyclicStabilization using (combine)
  open import CyclicTests using (module Test)
  import CyclicPrimaryImage
  open IsGroupHom

  module At {B G : Group₀} (c : Comm G) (f : GroupHom B G)
    (small : (u : fst B) → Period 3 G (fst f u))
    (a : fst G) (three : Period 3 G a) (apart : ¬ isInIm f a) where
    module K = Torsion G c 3
    private
      module A = GroupStr (snd G)
      module V = GroupStr (snd B)
      module P = Generated G a 2 three
      module Q = Cokernel f c
      module W = GroupStr (snd Q.Q)
      module T₃ = Test 2 (1 , tt) (1 , tt)
      u = compGroupHom P.hom Q.project
      s = combine c f P.hom

      abstract
        nonzero : ¬ (a ≡ A.1g)
        nonzero t = apart T.∣ V.1g , pres1 (snd f) ∙ sym t ∣₁

        live : ¬ isInKer u (1 , tt)
        live t = apart (Q.kernel a (cong (fst Q.project) (sym (A.·IdR _)) ∙ t))

        right : (v : fst B) (k : fst (C 3)) → isInKer s (v , k) → k ≡ GroupStr.1g (snd (C 3))
        right v k p = T₃.For.mono tt u live live
          (sym (W.·IdL _) ∙ cong (W._· fst u k) (sym (Q.kills _ T.∣ v , refl ∣₁))
            ∙ sym (pres· (snd Q.project) (fst f v) (fst P.hom k))
            ∙ cong (fst Q.project) p ∙ pres1 (snd Q.project) ∙ sym (pres1 (snd u)))

        inside : (v : fst B) (n : ℕ) → Period 3 G (fst f v A.· (pos n ℤ[ G ]· a))
        inside v n = pres· (snd K.scale) _ _ ∙ cong₂ A._·_ (small v)
          (powers G a 3 n ∙ cong (pos n ℤ[ G ]·_) three ∙ rUnitℤ· G (pos n))
          ∙ A.·IdL _

      lift : GroupHom (B ⊕ C 3) K.group
      lift = (λ { (v , k) → fst s (v , k) , inside v (fst k) }) ,
        makeIsGroupHom (λ x y → kerGroup≡ K.scale (pres· (snd s) x y))

      abstract
        inject : isInjective f → isInjective lift
        inject mono (v , k) p = ≡-× (mono v (sym (A.·IdR _) ∙ cong (fst f v A.·_)
          (sym (cong (fst P.hom) t ∙ pres1 (snd P.hom))) ∙ cong fst p)) t
          where
          t : k ≡ GroupStr.1g (snd (C 3))
          t = right v k (cong fst p)

    Span : fst G → Type₀
    Span x = T.∥ Σ[ n ∈ ℕ ] Σ[ v ∈ fst B ] (fst f v A.· (pos n ℤ[ G ]· a)) ≡ x ∥₁

    module By (span : (x : fst G) → Period 9 G x → Span x) where
      private
        abstract
          short : (x : fst G) → Period 3 G x → Span x
          short x t = span x (multiply G x 3 3 ∙ cong (pos 3 ℤ[ G ]·_) t ∙ rUnitℤ· G (pos 3))

          onto : isSurjective lift
          onto (x , e) = T.map (λ { (n , v , t) → (v , pos n ℤ[ C 3 ]· (1 , tt)) ,
            kerGroup≡ K.scale (cong (fst f v A.·_)
              (homPresℤ· P.hom (1 , tt) (pos n) ∙ cong (pos n ℤ[ G ]·_) (A.·IdR _)) ∙ t) })
            (short x e)

      abstract
        reduced : Reduced 3 G
        reduced x p = T.rec (A.is-set _ _) (λ { (n , v , t) →
          cong (pos 3 ℤ[ G ]·_) (sym t) ∙ inside v n }) (span x (multiply G x 3 3 ∙ p))

      product : isInjective f → GroupEquiv (B ⊕ C 3) K.group
      product mono = BijectionIsoToGroupEquiv (bijIso lift (inject mono) onto)

      line : ((v : fst B) → isInKer f v) → GroupEquiv (C 3) K.group
      line z = CyclicPrimaryImage.Three.chart G c a three nonzero λ x t → T.map
        (λ { (n , v , p) → n , sym (A.·IdL _) ∙ cong (A._· _) (sym (z v)) ∙ p }) (short x t)

open import Cubical.Foundations.Prelude
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.Group.MorphismProperties using
  (GroupEquivDirProd; compGroupEquiv; idGroupEquiv)
open import StemSeven.TorsionTransfer using (module Torsion)
open import SixthStageBottom using (X; E)
open import SeventhRimObstruction using (G; E₆)
open import SeventhRimExtension using (Generated; f; c; module B; E²)

import TernaryLine

module Primary = Torsion G c 3
record Choice : Type₀ where
  field
    a : fst G
    order : Period 3 G a
    separate : ¬ isInIm E₆ a
    cover : Generated a

module With (choice : Choice) where
  open Choice choice
  private
    abstract
      independent : ¬ isInIm f a
      independent p = separate (T.map (λ { (v , t) → fst E (fst v) , t }) p)

      small : (v : fst B.group) → Period 3 G (fst f v)
      small v = send {n = 3} E² (fst v) (snd v)

    module A = TernarySummand.At c f small a order independent
    module L = A.By (λ x t → cover x
      (multiply G x 3 9 ∙ cong (pos 3 ℤ[ G ]·_) t ∙ rUnitℤ· G (pos 3)))

  open L public using (reduced; line; product)

  module Via (e : GroupEquiv (C 3) B.group) (u : fst X) (p : Period 3 X u) where
    private
      module R = TernaryLine.At.Read X (π'-comm 21 {A = S₊∙ 5}) E² e
    one : ¬ (u ≡ 1π' 23) → isInKer E² u → GroupEquiv (C 3) Primary.group
    one nz q = L.line λ v → R.kills u p nz q (fst v) (snd v)

    two : ¬ isInKer E² u → GroupEquiv (C 3 ⊕ C 3) Primary.group
    two nz = compGroupEquiv (GroupEquivDirProd e idGroupEquiv)
      (L.product λ v t → kerGroup≡ B.scale (R.reflects u p nz (fst v) (snd v) t))
