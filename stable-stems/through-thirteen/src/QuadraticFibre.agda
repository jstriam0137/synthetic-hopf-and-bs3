{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module QuadraticFibre where

-- A quadratic coextension can vary by either of the two unstable
-- generators, even with its collapse and stable value both prescribed.
-- The four lifts below are actual classes of maps into the James stage.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; compEquiv; _≃_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; bot□)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import SevenFibreHopf using (module Adj)
open import BinaryJamesFour using (E)
open import EleventhDescent using (A)
open import ElevenStability using (stabilize; Stable)
open import ElevenFive using (kernel)
open import OctonionicInvolution using (a)
open import KleinKernel using (Klein)
open import SuspensionComposition using (iterate)
open import CyclicSubgroup using (module Orbit)
import StemSeven.JamesReading as J
import ElevenQuadratic as Q
import FiveCoextensionCell
import FiveJames
import EtaTop
import NineWhitehead
import PrimaryEpsilon
open IsGroupHom
open ST using (∣_∣₂)

private
  module L = Adj (S₊∙ 4) 14
  X = π'Gr 14 (S₊∙ 4)
  Y = π'Gr 14 J.stage
  Z = π'Gr 14 (S₊∙ 8)
  module B = GroupStr (snd X)
  module C = GroupStr (snd Y)
  module D = GroupStr (snd Z)
  module U = GroupStr (snd A)
  module V = GroupStr (snd Stable)
  inc : S₊∙ 4 →∙ J.stage
  inc = P.inr , refl
  bottom = π'∘∙Hom 14 inc
  project = π'∘∙Hom 14 J.collapse
  read : GroupHom Y A
  read = compGroupHom (π'∘∙Hom 14 J.read-word) L.up

  opaque
    triangle : (z : fst X) → fst read (fst bottom z) ≡ fst E z
    triangle = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong (fst L.up) (cong ∣_∣₂ (sym (∘∙-assoc J.read-word inc u)
        ∙ cong (_∘∙ u) (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt FiveJames.bottom-unit))))
      ∙ sym (cong ∣_∣₂ (bot□ {A = S₊∙ 4} 14 u))

    killed : (z : fst X) → isInKer project (fst bottom z)
    killed = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong ∣_∣₂ (constantPointed≡ (J.collapse ∘∙ (inc ∘∙ u)) refl)

  e₁ = fst EtaTop.post NineWhitehead.bottom
  e₂ = fst EtaTop.post (fst (iterate 13 5 1) PrimaryEpsilon.ε₆)

  translate : fst Klein → fst X
  translate (i , j) = (pos (fst i) ℤ[ X ]· e₁) B.· (pos (fst j) ℤ[ X ]· e₂)

  opaque
    suspended : (k : fst Klein) → fst E (translate k) ≡ fst (fst (fst kernel) k)
    suspended (i , j) = pres· (snd E) _ _ ∙ cong₂ U._·_
      (homPresℤ· E e₁ (pos (fst i))) (homPresℤ· E e₂ (pos (fst j)))

Coextension : Type₀
Coextension = Σ[ u ∈ fst Y ] fst project u ≡ ∣ suspMap 13 a ∣₂

realize : Coextension → fst A
realize u = fst read (fst u)

seed : Q.Null → Coextension
seed p = ∣ F.lift ∣₂ , cong ∣_∣₂ F.projection
  where module F = FiveCoextensionCell.Along.Fill a p

seed-value : (p : Q.Null) → realize (seed p) ≡ Q.With.x p
seed-value p = refl

module At (u : Coextension) where
  x = realize u
  Fibre : fst A → Type₀
  Fibre y = fst stabilize y ≡ fst stabilize x

  private
    module O = Orbit stabilize (fst stabilize x) Fibre (λ _ → V.is-set _ _)
      (λ _ q → q) (λ { (y , p) (z , q) →
        pres· (snd stabilize) y z ∙ cong₂ V._·_ p q ∙ V.·IdR _ })

  chart : fst Klein ≃ (Σ[ y ∈ fst A ] Fibre y)
  chart = compEquiv (fst kernel) (O.At.action (x , refl))

  lift-class : fst Klein → Coextension
  lift-class k = fst u C.· fst bottom (translate k) ,
    pres· (snd project) _ _ ∙ cong₂ D._·_ (snd u) (killed (translate k)) ∙ D.·IdR _

  value : (k : fst Klein) → realize (lift-class k) ≡ fst (fst chart k)
  value k = pres· (snd read) _ _ ∙ cong (x U.·_) (triangle (translate k) ∙ suspended k)

  section : (y : fst A) → Fibre y → Σ[ v ∈ Coextension ] realize v ≡ y
  section y p = lift-class i , value i ∙ cong fst (secEq chart (y , p))
    where i = invEq chart (y , p)

-- Normalization to the distinguished binary Toda value does not cut
-- down the four possible lifts. Odd multiples preserve the collapse.
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Fin.Base using (Fin; fone)
open import Cubical.Data.Empty as Empty using ()
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
import Cubical.HITs.PropositionalTruncation as T
open import ThreeByThree using (send; Period)
open import StemSeven.TorsionTransfer using (inverse)
open import OctonionicInvolution using (twice)
open import ElevenCanonicalTwo using (d)
open import ElevenLowChoices using (FiveChoice)
import ElevenBinaryLift

private
  mark : fst Z
  mark = ∣ suspMap 13 a ∣₂

  open import Cubical.Data.Nat.Properties using (znots; snotz; injSuc)
  zero≠one : 0 ≡ 1 → Empty.⊥
  zero≠one = znots
  four≠one : 4 ≡ 1 → Empty.⊥
  four≠one p = snotz (injSuc p)

  opaque
    two : Period 2 Z mark
    two = send {n = 2} (suspMapπ'Hom {A = S₊∙ 7} 13) ∣ a ∣₂ twice

    fixes : (i : Fin 8) → pos (fst i) ℤ[ ℤGroup/ 8 ]· i ≡ fone →
      pos (fst i) ℤ[ Z ]· mark ≡ mark
    fixes (0 , _) p = Empty.rec (zero≠one (cong fst p))
    fixes (1 , _) p = D.·IdR _
    fixes (2 , _) p = Empty.rec (four≠one (cong fst p))
    fixes (3 , _) p = sym (D.·IdR _) ∙ snd (inverse 2 3 1 1 refl) Z mark two
    fixes (4 , _) p = Empty.rec (zero≠one (cong fst p))
    fixes (5 , _) p = sym (D.·IdR _) ∙ snd (inverse 2 5 1 2 refl) Z mark two
    fixes (6 , _) p = Empty.rec (four≠one (cong fst p))
    fixes (7 , _) p = sym (D.·IdR _) ∙ snd (inverse 2 7 1 3 refl) Z mark two
    fixes (8 , ())

module Normalized (p : Q.Null) where
  private
    module N = ElevenBinaryLift.With.N p
    n = fst N.i
    u = fst (seed p)

  normalized : Coextension
  normalized = pos n ℤ[ Y ]· (pos 63 ℤ[ Y ]· u) ,
    homPresℤ· project _ (pos n)
    ∙ cong (pos n ℤ[ Z ]·_) (homPresℤ· project u (pos 63)
       ∙ cong (pos 63 ℤ[ Z ]·_) (snd (seed p))
       ∙ sym (D.·IdR _) ∙ snd (inverse 2 63 1 31 refl) Z mark two)
    ∙ fixes N.i N.self-inverse

  stable : fst stabilize (realize normalized) ≡ d
  stable = cong (fst stabilize)
    (homPresℤ· read _ (pos n) ∙ cong (pos n ℤ[ A ]·_) (homPresℤ· read u (pos 63)))
    ∙ N.normalized

  section : (t : FiveChoice) → Σ[ v ∈ Coextension ] realize v ≡ fst t
  section (y , q) = At.section normalized y (q ∙ sym stable)

all-lifts : (t : FiveChoice) → T.∥ Σ[ v ∈ Coextension ] realize v ≡ fst t ∥₁
all-lifts t = T.map (λ p → Normalized.section p t) Q.inhabited
