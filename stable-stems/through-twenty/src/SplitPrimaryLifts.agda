{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SplitPrimaryLifts where

-- A section over the primary factor suffices when multiplication by
-- the kernel exponent is invertible on the complementary factor.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Int using (pos; pos+)
open import Cubical.Data.Sigma using (≡-×)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import CyclicStabilization using (combine)
open import DyadicPowers using (dyadic; size)
import JamesDifferential
import SplitThroughKernel
open IsGroupHom

module Scalar {A B K U L : Group₀} (n : ℕ) (c : Comm A)
  (p : GroupHom A B) (onto : isSurjective p)
  (k : GroupEquiv K (kerGroup p))
  (killed : (x : fst A) → isInKer p x → pos n ℤ[ A ]· x ≡ GroupStr.1g (snd A))
  (e : GroupEquiv (DirProd U L) B)
  (divide : GroupHom L L) (undo : (y : fst L) → pos n ℤ[ L ]· fst divide y ≡ y)
  (s : GroupHom U A)
  (hit : (x : fst U) → fst p (fst s x) ≡ fst (fst e) (x , GroupStr.1g (snd L))) where
  private
    module X = GroupStr (snd A)
    module Y = GroupStr (snd B)
    module P = GroupStr (snd U)
    module Q = GroupStr (snd L)
    module D = JamesDifferential.Along.Onto p (Torsion.scale A c n) killed onto

    right : GroupHom L (DirProd U L)
    fst right y = P.1g , y
    snd right = makeIsGroupHom (λ _ _ → ≡-× (sym (P.·IdR _)) refl)
    j = compGroupHom right (GroupEquiv→GroupHom e)

    abstract
      down : (b : fst B) → fst p (fst D.hom b) ≡ pos n ℤ[ B ]· b
      down b = T.rec (Y.is-set _ _) (λ { (v , q) →
        cong (fst p) (cong (fst D.hom) (sym q) ∙ D.triangle v)
          ∙ homPresℤ· p v (pos n) ∙ cong (pos n ℤ[ B ]·_) q }) (onto b)

  liftComplement : GroupHom L A
  liftComplement = compGroupHom divide (compGroupHom j D.hom)
  abstract
    complement : (y : fst L) → fst p (fst liftComplement y) ≡ fst (fst e) (P.1g , y)
    complement y = down _ ∙ sym (homPresℤ· j (fst divide y) (pos n)) ∙ cong (fst j) (undo y)

  private
    join = combine c s liftComplement
    section = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e)) join
    abstract
      over : (z : fst (DirProd U L)) → fst p (fst join z) ≡ fst (fst e) z
      over (x , y) = pres· (snd p) _ _ ∙ cong₂ Y._·_ (hit x) (complement y)
        ∙ sym (pres· (snd e) (x , Q.1g) (P.1g , y))
        ∙ cong (fst (fst e)) (≡-× (P.·IdR x) (Q.·IdL y))
      splits : (b : fst B) → fst p (fst section b) ≡ b
      splits b = over (invEq (fst e) b) ∙ secEq (fst e) b
    include : GroupHom (kerGroup p) A
    include = fst , makeIsGroupHom (λ _ _ → refl)
    module S = SplitThroughKernel.Split c include p section (kerGroup≡ p) snd
      (λ x h → T.∣ (x , h) , refl ∣₁) splits

  chart : GroupEquiv (DirProd K (DirProd U L)) A
  chart = compGroupEquiv (GroupEquivDirProd k e) S.chart

  abstract
    value : (x : fst K) (z : fst (DirProd U L)) →
      fst (fst chart) (x , z) ≡ fst (fst (fst k) x) X.· fst join z
    value x z = cong (fst (fst (fst k) x) X.·_) (cong (fst join) (retEq (fst e) z))

    kernel : (x : fst K) →
      fst (fst chart) (x , P.1g , Q.1g) ≡ fst (fst (fst k) x)
    kernel x = value x _ ∙ cong (fst (fst (fst k) x) X.·_) (pres1 (snd join)) ∙ X.·IdR _

    primary : (u : fst U) →
      fst (fst chart) (GroupStr.1g (snd K) , u , Q.1g) ≡ fst s u
    primary u = value _ _ ∙ cong₂ X._·_ (cong fst (pres1 (snd k)))
      (cong (fst s u X.·_) (pres1 (snd liftComplement)) ∙ X.·IdR _) ∙ X.·IdL _

    projects : (x : fst K) (z : fst (DirProd U L)) →
      fst p (fst (fst chart) (x , z)) ≡ fst (fst e) z
    projects x z = cong (fst p) (value x z) ∙ pres· (snd p) _ _
      ∙ cong₂ Y._·_ (snd (fst (fst k) x)) (over z) ∙ Y.·IdL _

module Division {L : Group₀} (d : GroupEquiv L L)
  (doubles : (x : fst L) → fst (fst d) x ≡ GroupStr._·_ (snd L) x x) where
  divide : ℕ → GroupHom L L
  divide zero = idGroupHom
  divide (suc r) = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv d)) (divide r)
  abstract
    cancel : (r : ℕ) (y : fst L) → dyadic L r (fst (divide r) y) ≡ y
    cancel zero y = refl
    cancel (suc r) y = cong (dyadic L 1) (cancel r v) ∙ sym (doubles v) ∙ secEq (fst d) y
      where
      v : fst L
      v = invEq (fst d) y
    scale : (r : ℕ) (y : fst L) → pos (size r) ℤ[ L ]· y ≡ dyadic L r y
    scale zero y = GroupStr.·IdR (snd L) y
    scale (suc r) y = cong (λ j → j ℤ[ L ]· y) (pos+ (size r) (size r))
      ∙ distrℤ· L y (pos (size r)) (pos (size r)) ∙ cong (dyadic L 1) (scale r y)
    undo : (r : ℕ) (y : fst L) → pos (size r) ℤ[ L ]· fst (divide r) y ≡ y
    undo r y = scale r _ ∙ cancel r y

module Dyadic (r : ℕ) {A B K U L : Group₀} (c : Comm A)
  (p : GroupHom A B) (onto : isSurjective p)
  (k : GroupEquiv K (kerGroup p))
  (killed : (x : fst A) → isInKer p x → pos (size r) ℤ[ A ]· x ≡ GroupStr.1g (snd A))
  (e : GroupEquiv (DirProd U L) B) (d : GroupEquiv L L)
  (doubles : (x : fst L) → fst (fst d) x ≡ GroupStr._·_ (snd L) x x)
  (s : GroupHom U A)
  (hit : (x : fst U) → fst p (fst s x) ≡ fst (fst e) (x , GroupStr.1g (snd L))) where
  private module D = Division d doubles
  open Scalar (size r) c p onto k killed e (D.divide r) (D.undo r) s hit public

module Along = Dyadic 3
