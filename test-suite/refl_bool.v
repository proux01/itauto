From Stdlib Require Import Bool Arith.
Require Import Cdcl.ReifClasses.

Lemma is_true_le : forall a b, a <= b <-> is_true (a <=? b).
Proof.
  intros.
  rewrite <- Nat.leb_le.
  unfold Is_true.
  destruct (a <=? b); intuition congruence.
Qed.

#[local] Instance leb_le : Reflect.Rbool2 leb := Reflect.mkrbool2 _ _ leb le is_true_le.
#[local] Instance le_leb : Reflect.RProp2 le := Reflect.mkrProp2 _ _ le leb is_true_le.

Require Import Cdcl.Itauto.
From Stdlib Require Import Uint63.

Lemma map : forall a b, (a <=? b) = true -> a <= b.
Proof.
  intros a b.
  vitautog.
Qed.
