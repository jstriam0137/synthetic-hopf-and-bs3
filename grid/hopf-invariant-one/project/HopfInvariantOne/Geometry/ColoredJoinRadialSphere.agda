{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ColoredJoinRadialSphere where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; equivToIso)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (Σ-syntax; Σ-cong-iso-snd; Σ-contractFstIso; ΣPathP)
open import Cubical.HITs.Pushout.Base using (cofib∙; inl; inr; push)
open import Cubical.HITs.Susp.Base using (Susp∙; north; south; merid)
open import Cubical.HITs.Susp.Properties using (toΩ→fromSusp)
open import Cubical.Homotopy.Loopspace using (Ω)
open import HopfInvariantOne.Geometry.ColoredJoinAttachmentFaces using (module Pair)
import HopfInvariantOne.Geometry.CofiberCounit as C
import HopfInvariantOne.Geometry.ColoredJoinRadialEquivalence as Rad

private
  -- Naturality of a representable mapping isomorphism in arbitrary targets
  -- identifies its geometric map and provides both inverse homotopies.
  represent : ∀ {ℓ} {X Y : Type ℓ} (f : X → Y)
    (m : (Z : Type ℓ) → Iso (Y → Z) (X → Z))
    (p : {Z : Type ℓ} (w : Y → Z) → Iso.fun (m Z) w ≡ (λ x → w (f x))) → Iso X Y
  Iso.fun (represent f m p) = f
  Iso.inv (represent {X = X} f m p) = Iso.inv (m X) (λ x → x)
  Iso.ret (represent {X = X} f m p) x = funExt⁻ (sym (p (Iso.inv (m X) (λ x → x))) ∙ Iso.sec (m X) (λ x → x)) x
  Iso.sec (represent {Y = Y} f m p) y = funExt⁻ (isoFunInjective (m Y) _ _
    (p (λ x → f (Iso.inv (represent f m p) x))
    ∙ funExt (λ x → cong f (Iso.ret (represent f m p) x)) ∙ sym (p (λ x → x)))) y

module At {ℓ : Level} {B D : Type ℓ} (bd : B → D) where
  module F = Pair bd
  Q = cofib∙ bd
  Q' = cofib∙ F.enter
  data Model : Type ℓ where
    base : Model
    loop : D → base ≡ base
    face : (b : B) → refl ≡ loop (bd b)
  model : Pointed ℓ
  model = Model , base
  module W (Z : Type ℓ) where
    Packet = Σ[ z ∈ Z ] C.ConeData bd (Ω (Z , z))
    free : Iso (Model → Z) Packet
    Iso.fun free w = w base , (λ d j → w (loop d j)) , (λ b i j → w (face b i j))
    Iso.inv free (z , v , h) base = z
    Iso.inv free (z , v , h) (loop d i) = v d i
    Iso.inv free (z , v , h) (face b i j) = h b i j
    Iso.sec free _ = refl
    Iso.ret free w i base = w base
    Iso.ret free w i (loop d j) = w (loop d j)
    Iso.ret free w i (face b j k) = w (face b j k)

    disk : Iso (typ Q' → Z) (Σ[ z ∈ Z ] C.ConeData F.enter (Z , z))
    Iso.fun disk w = w (inl tt) , (λ d → w (inr d)) , λ b i → w (push b i)
    Iso.inv disk (z , v , h) = C.cofiber-extension F.enter z v h
    Iso.sec disk _ = refl
    Iso.ret disk w i (inl tt) = w (inl tt)
    Iso.ret disk w i (inr d) = w (inr d)
    Iso.ret disk w i (push b j) = w (push b j)
    disk-read : Iso (Model → Z) (typ Q' → Z)
    disk-read = compIso free (compIso (Σ-cong-iso-snd λ z → equivToIso (Rad.At.equivalence bd (Z , z))) (invIso disk))

    Legs : (n : Z) → Type ℓ
    Legs n = Σ[ s ∈ Z ] (n ≡ s)
    Middle : (n : Z) → Legs n → Type ℓ
    Middle n (s , p) = Σ[ v ∈ (D → n ≡ s) ] ((b : B) → p ≡ v (bd b))
    Room = Σ[ n ∈ Z ] Σ (Legs n) (Middle n)
    expanded : Iso (typ (Susp∙ (typ Q)) → Z) Room
    Iso.fun expanded w = w north , (w south , (λ i → w (merid (inl tt) i))) ,
      (λ d i → w (merid (inr d) i)) , (λ b j i → w (merid (push b j) i))
    Iso.inv expanded (n , (s , p) , v , h) north = n
    Iso.inv expanded (n , (s , p) , v , h) south = s
    Iso.inv expanded (n , (s , p) , v , h) (merid (inl tt) i) = p i
    Iso.inv expanded (n , (s , p) , v , h) (merid (inr d) i) = v d i
    Iso.inv expanded (n , (s , p) , v , h) (merid (push b j) i) = h b j i
    Iso.sec expanded _ = refl
    Iso.ret expanded w i north = w north
    Iso.ret expanded w i south = w south
    Iso.ret expanded w i (merid (inl tt) j) = w (merid (inl tt) j)
    Iso.ret expanded w i (merid (inr d) j) = w (merid (inr d) j)
    Iso.ret expanded w i (merid (push b k) j) = w (merid (push b k) j)
    susp-read : Iso (Model → Z) (typ (Susp∙ (typ Q)) → Z)
    susp-read = compIso free (compIso
      (Σ-cong-iso-snd λ n → invIso (Σ-contractFstIso {B = Middle n} (isContrSingl n))) (invIso expanded))

  r = Iso.fun (W.disk-read Model) (λ x → x)
  k = Iso.fun (W.susp-read Model) (λ x → x)
  private
    rn : {Z : Type ℓ} (w : Model → Z) (x : typ Q') → Iso.fun (W.disk-read Z) w x ≡ w (r x)
    rn w (inl tt) = refl
    rn w (inr (inl d)) = refl
    rn w (inr (inr tt)) = refl
    rn w (inr (push d i)) = refl
    rn w (push (inl d) j) = refl
    rn w (push (inr (inl b)) j) = refl
    rn w (push (inr (inr tt)) j) = refl
    rn w (push (inr (push b i)) j) = refl
    rn w (push (push b i) j) = refl
    kn : {Z : Type ℓ} (w : Model → Z) (x : typ (Susp∙ (typ Q))) → Iso.fun (W.susp-read Z) w x ≡ w (k x)
    kn w north = refl
    kn w south = refl
    kn w (merid (inl tt) i) = refl
    kn w (merid (inr d) i) = refl
    kn w (merid (push b j) i) = refl
  cone-model : Q' ≃∙ model
  cone-model = isoToEquiv (represent r W.disk-read (λ w → funExt (rn w))) , refl
  susp-model : Susp∙ (typ Q) ≃∙ model
  susp-model = isoToEquiv (represent k W.susp-read (λ w → funExt (kn w))) , refl
  orientation : Susp∙ (typ Q) ≃∙ Q'
  orientation = compEquiv∙ susp-model (invEquiv∙ cone-model)

  module Compute (Y : Pointed ℓ) (v : C.ConeData bd (Ω Y)) where
    private
      h : model →∙ Y
      h = Iso.inv (W.free (typ Y)) (pt Y , v) , refl
      from-cone = C.cone-to-map F.enter Y (Rad.At.radial bd Y v)
      from-susp = toΩ→fromSusp (C.cone-to-map bd (Ω Y) v)
      r-track : from-cone ≡ h ∘∙ ≃∙map cone-model
      r-track = ΣPathP ((funExt λ where
        (inl tt) → refl
        (inr (inl d)) → refl
        (inr (inr tt)) → refl
        (inr (push d i)) → refl
        (push (inl d) j) → refl
        (push (inr (inl b)) j) → refl
        (push (inr (inr tt)) j) → refl
        (push (inr (push b i)) j) → refl
        (push (push b i) j) → refl) , rUnit refl)
      k-track : from-susp ≡ h ∘∙ ≃∙map susp-model
      k-track = ΣPathP ((funExt λ where
        north → refl
        south → refl
        (merid (inl tt) i) → refl
        (merid (inr d) i) → refl
        (merid (push b j) i) → refl) , rUnit refl)
    suspended : from-cone ∘∙ ≃∙map orientation ≡ from-susp
    suspended = cong (_∘∙ ≃∙map orientation) r-track
      ∙ ∘∙-assoc h (≃∙map cone-model) (≃∙map orientation)
      ∙ cong (h ∘∙_) (sym (∘∙-assoc (≃∙map cone-model) (≃∙map (invEquiv∙ cone-model)) (≃∙map susp-model))
        ∙ cong (_∘∙ ≃∙map susp-model) (≃∙→ret/sec∙ cone-model .snd) ∙ ∘∙-idʳ (≃∙map susp-model))
      ∙ sym k-track
